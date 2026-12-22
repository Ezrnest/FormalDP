/* Offline explorer. All text from Lean and the ledger is rendered as text, never HTML. */
"use strict";
(() => {
  const $ = id => document.getElementById(id);
  const data = window.PROOF_GRAPH;
  if (!data) { $("empty").hidden = false; $("empty").textContent = "Graph data missing. Run python scripts/build_proof_graph.py and open the generated page."; return; }
  for (const n of data.nodes) for (const field of ["deps", "typeDeps", "valueDeps"])
    n[field] = n[field].map(i => data.symbols[i]);
  delete data.symbols;
  const nodes = new Map(data.nodes.map(n => [n.id, n]));
  const modules = new Map(data.modules.map(n => [n.id, n]));
  const externals = new Map(data.externals.map(n => [n.id, {...n, external: true, topic: "External"}]));
  const topics = [...new Set(data.modules.map(m => m.topic).filter(t => !["Overview", "Papers"].includes(t)))];
  const palette = ["#6c9b80", "#8e94be", "#6496ad", "#b99a65", "#9c80a8", "#b77c71", "#83a363", "#749f9c", "#be8d68", "#7890b0", "#a99569", "#8d9f74", "#b4899d", "#7a9a99", "#94849c"];
  const colors = Object.fromEntries(topics.map((t, i) => [t, palette[i % palette.length]]));
  const topicLabels = {LinearAlgebra:"Linear algebra", PrivateStatistics:"Private statistics",
    LowerBounds:"Lower bounds", UpperBounds:"Upper bounds", FiniteSample:"Finite sample", VanTrees:"van Trees"};
  const kindLabels = {theorem:"Theorem / lemma", definition:"Definition", inductive:"Inductive type",
    constructor:"Constructor", recursor:"Recursor", opaque:"Opaque declaration", axiom:"Axiom"};
  const scopes = new Map([...$("regime").options].map(option => [option.value, option.textContent]));
  const examples = [
    ["zCDP local minimax limit", "FormalDP.DQMDensityModel.unifiedLocal_minimax_tendsto"],
    ["(ε, δ)-DP attaining estimators", "FormalDP.CentralDQMDensityModel.exists_allRegime_efficiency_attaining_sequence"],
    ["van Trees risk from client information bounds", "FormalDP.federatedVanTrees_of_clientTraces"],
    ["Finite-sample vector mean rates", "FormalDP.vectorMinimaxRisk_transition_rate"]
  ];
  function scopeLabel(track) { return scopes.get(track) || "Shared library"; }
  function paperStatus(entry) { return entry.status || "Cross-reference"; }
  function countLabel(n, name, plural = name + "s") { return `${n} ${n === 1 ? name : plural}`; }
  let state = {}, selected = null, currentGraph = null, searchTimer, graphCache = new Map();
  const paperForDecl = new Map();
  for (const p of data.papers) for (const d of p.declarations) {
    if (!paperForDecl.has(d)) paperForDecl.set(d, []);
    paperForDecl.get(d).push(p);
  }

  function element(tag, text, className) {
    const e = document.createElement(tag); if (text !== undefined) e.textContent = text;
    if (className) e.className = className; return e;
  }
  function button(text, action, className = "list-button") {
    const e = element("button", text, className); e.addEventListener("click", action); return e;
  }
  function link(text, href) {
    const e = element("a", text); e.href = href; e.target = "_blank"; e.rel = "noopener"; return e;
  }
  function short(id) { return id.split(".").slice(-1)[0]; }
  function allowed(n) { return state.regime === "all" || !n.regime || n.regime === "shared" || n.regime === state.regime; }
  function sourceHref(path, line = 1) {
    return "source/" + path.split("/").map(encodeURIComponent).join("/") + ".html#L" + line;
  }
  function statusClass(status) {
    if (!status || /待核对|未完成|待完成|暂缓/.test(status)) return "pending";
    if (/部分|条件|未闭合/.test(status)) return "partial";
    if (/差异/.test(status)) return "difference";
    return "";
  }
  function navigate(patch) {
    const next = {...state, ...patch}; delete next.selected;
    const params = new URLSearchParams();
    for (const [k, v] of Object.entries(next)) if (v !== "" && v != null && v !== false) params.set(k, String(v));
    const hash = params.toString();
    if (location.hash.slice(1) !== hash) history.pushState(null, "", "#" + hash);
    render();
  }
  function focus(view, id, extra = {}) {
    navigate({view, focus:id, topic:"", module:"", depth:"1", direction:"dependencies", ...extra});
  }
  function graphFromEdges(items, edges) {
    const map = new Map(items.map(n => [n.id, n])), before = new Map(), after = new Map();
    const filtered = edges.filter(e => e.source !== e.target && map.has(e.source) && map.has(e.target));
    for (const id of map.keys()) { before.set(id, []); after.set(id, []); }
    for (const e of filtered) { before.get(e.target).push(e.source); after.get(e.source).push(e.target); }
    return {map, edges:filtered, before, after};
  }
  function moduleGraph() {
    const items = data.modules.filter(m => !m.aggregate && allowed(m)).map(m => ({...m, view:"module"}));
    let edges = [];
    for (const m of [...items]) for (const d of m.imports) {
      if (modules.has(d)) edges.push({source:d, target:m.id, kind:"import"});
      else if (state.external) {
        if (!items.some(n => n.id === d)) items.push({id:d, topic:"External", external:true, view:"module"});
        edges.push({source:d, target:m.id, kind:"import"});
      }
    }
    return graphFromEdges(items, edges);
  }
  function declarationGraph() {
    const key = `decl:${state.external}:${state.generated}:${state.regime}`;
    if (graphCache.has(key)) return graphCache.get(key);
    const visible = new Map(data.nodes.filter(n => allowed(n) && (state.generated || !n.generated)).map(n => [n.id, {...n, view:"theorem"}]));
    const edges = [];
    for (const n of visible.values()) {
      if (n.external) continue;
      const deps = new Map(), seen = new Set([n.id]);
      const typeSet = new Set(n.typeDeps);
      const queue = n.deps.map(d => [d, false, typeSet.has(d) ? "type" : "proof"]);
      for (let i = 0; i < queue.length; i++) {
        const [d, folded, kind] = queue[i];
        if (seen.has(d)) continue; seen.add(d);
        if (visible.has(d)) deps.set(d, {source:d, target:n.id, folded, kind});
        else if (nodes.has(d) && allowed(nodes.get(d))) {
          for (const next of nodes.get(d).deps) queue.push([next, true, kind]);
        } else if (state.external && externals.has(d)) {
          visible.set(d, {...externals.get(d), view:"theorem"});
          deps.set(d, {source:d, target:n.id, folded, kind});
        }
      }
      edges.push(...deps.values());
    }
    const g = graphFromEdges([...visible.values()], edges);
    if (graphCache.size >= 3) graphCache.delete(graphCache.keys().next().value);
    graphCache.set(key, g); return g;
  }
  function overviewGraph() {
    const items = topics.map(t => ({id:t, label:topicLabels[t] || t, topic:t, view:"overview", count:data.modules.filter(m => m.topic === t && !m.aggregate && allowed(m)).length})).filter(n => n.count);
    const counts = new Map();
    for (const m of data.modules) {
      if (m.aggregate || !allowed(m)) continue;
      for (const d of m.imports) {
        const dep = modules.get(d);
        if (!dep || dep.topic === m.topic || dep.aggregate || !allowed(dep)) continue;
        const key = `${dep.topic}\0${m.topic}`;
        counts.set(key, (counts.get(key) || 0) + 1);
      }
    }
    const edges = [...counts].map(([key, count]) => {
      const [source, target] = key.split("\0"); return {source, target, count, kind:"topic"};
    });
    return graphFromEdges(items, edges);
  }
  function paperGraph() {
    return graphFromEdges(data.papers.filter(allowed).map(p => ({...p, view:"paper"})),
      data.paperEdges.map(e => ({...e, kind:"paper", folded:true})));
  }
  function neighborhood(g, seeds) {
    const maxNodes = state.limit === "all" ? Infinity : Number(state.limit);
    const chosen = new Set(seeds.filter(id => g.map.has(id)));
    let layer = [...chosen], depth = state.depth === "all" ? Infinity : Number(state.depth || 1), clipped = false;
    while (depth-- > 0 && layer.length) {
      const next = [];
      for (const id of layer) {
        const neighbors = state.direction === "users" ? g.after.get(id) :
          state.direction === "both" ? [...g.before.get(id), ...g.after.get(id)] : g.before.get(id);
        for (const d of neighbors || []) if (!chosen.has(d)) {
          if (chosen.size >= maxNodes) { clipped = true; continue; }
          chosen.add(d); next.push(d);
        }
      }
      layer = next;
    }
    return {chosen, clipped};
  }

  const cy = cytoscape({container:$("graph"), elements:[], minZoom:.005, maxZoom:3,
    selectionType:"single", style:[
      {selector:"node", style:{"shape":"round-rectangle", "background-color":"#fffefa", "border-color":"data(color)", "border-width":1.5,
        "label":"data(label)", "color":"#2d443c", "font-family":"-apple-system, sans-serif", "font-size":10,
        "text-wrap":"wrap", "text-max-width":155, "text-valign":"center", "text-halign":"center", "width":174, "height":57,
        "overlay-opacity":0}},
      {selector:"node[view = 'overview']", style:{"width":126,"height":52,"font-size":12,"border-width":2,"background-color":"#f6f9f1"}},
      {selector:"node[external]", style:{"border-style":"dashed", "border-color":"#b7bdb8", "color":"#87928b", "background-color":"#f7f7f4"}},
      {selector:"node.focus", style:{"border-width":3,"background-color":"#eaf2df"}},
      {selector:"node:selected", style:{"border-width":3,"border-color":"#294d3d","background-color":"#eaf2df"}},
      {selector:"edge", style:{"width":1,"line-color":"#c2cec0","target-arrow-color":"#a3b5a0","target-arrow-shape":"triangle",
        "arrow-scale":.7,"curve-style":"bezier","opacity":.75}},
      {selector:"edge[folded]", style:{"line-style":"dashed"}},
      {selector:"edge[kind = 'type']", style:{"line-color":"#a5b7cf","target-arrow-color":"#a5b7cf"}},
      {selector:".dim", style:{"opacity":.14}},
      {selector:"edge.highlight", style:{"line-color":"#5e8763","target-arrow-color":"#5e8763","width":2,"opacity":1}}
    ]});

  function draw(g, ids) {
    const elements = [], drawn = new Set(ids);
    for (const id of ids) {
      const n = g.map.get(id); if (!n) continue;
      let label = n.label || (n.view === "module" ? id.split(".").slice(-2).join(".\n") : short(id).replaceAll("_", " "));
      if (label.length > 100) label = label.slice(0, 97) + "…";
      if (n.view === "overview") label += `\n${countLabel(n.count, "module")}`;
      if (n.view === "paper") label += `\n[${paperStatus(n).slice(0,16)}]`;
      elements.push({data:{id, label, view:n.view, color:colors[n.topic] || "#869b82", ...(n.external ? {external:true} : {})}, classes:id === state.focus ? "focus" : ""});
    }
    let edgeCount = 0;
    for (const e of g.edges) if (drawn.has(e.source) && drawn.has(e.target)) {
      const {folded, ...fields} = e;
      elements.push({data:{...fields, id:`edge:${edgeCount++}`, ...(folded ? {folded:true} : {})}});
    }
    cy.batch(() => { cy.elements().remove(); cy.add(elements); });
    if (ids.length && state.view === "overview") {
      // Topic aggregation can contain cycles even though module imports are acyclic.
      // Fixed conceptual bands keep the overview legible and stable across builds.
      const rows = [["Applications","Efficiency","Extensions"],["LowerBounds","UpperBounds","Contraction","Reductions"],
        ["Setup","Geometry","FiniteSample","VanTrees"],["Statistics","PrivateStatistics","Privacy"],["Analysis","LinearAlgebra","Probability"]]
        .map(row => row.filter(id => drawn.has(id))).filter(row => row.length);
      const positions = {};
      rows.forEach((row,y) => row.forEach((id,x) => positions[id]={x:(x-(row.length-1)/2)*153,y:y*85}));
      cy.layout({name:"preset",positions,padding:24,fit:true}).run();
    } else if (ids.length > 500) {
      cy.layout({name:"grid",padding:35,avoidOverlap:true}).run();
      $("notice").textContent = "Large graphs use a grid. Search or double-click a node to explore its dependencies.";
    } else if (ids.length) cy.layout({name:"dagre", rankDir:"BT", rankSep:55, nodeSep:22, edgeSep:8, padding:35, animate:false, ranker:"tight-tree"}).run();
    $("graph-count").textContent = `${countLabel(ids.length, "node")} · ${countLabel(edgeCount, "edge")}`;
    if (state.focus && cy.getElementById(state.focus).length && cy.zoom() < .65) {
      cy.zoom(.65); cy.center(cy.getElementById(state.focus));
    }
    if (state.focus && cy.getElementById(state.focus).length) cy.getElementById(state.focus).select();
  }

  function readState() {
    const p = new URLSearchParams(location.hash.slice(1));
    const view = ["overview","module","theorem","paper"].includes(p.get("view")) ? p.get("view") : "overview";
    state = {view, focus:p.get("focus") || "", topic:p.get("topic") || "", module:p.get("module") || "",
      depth:["1","2","all"].includes(p.get("depth")) ? p.get("depth") : "1",
      direction:["dependencies","users","both"].includes(p.get("direction")) ? p.get("direction") : "dependencies",
      limit:["180","500","all"].includes(p.get("limit")) ? p.get("limit") : "180",
      regime:scopes.has(p.get("regime")) ? p.get("regime") : "all",
      external:p.get("external") === "true", generated:p.get("generated") === "true"};
  }
  function render() {
    readState(); selected = null;
    $("regime").value = state.regime; renderTopics();
    document.querySelectorAll("[data-view]").forEach(b => b.classList.toggle("active", b.dataset.view === state.view));
    $("direction").value = state.direction; $("depth").value = state.depth;
    $("limit").value = state.limit;
    $("external").checked = state.external; $("generated").checked = state.generated;
    $("direction").disabled = $("depth").disabled = true;
    $("focus-hint").textContent = "Select a node to change direction or depth.";
    $("external").disabled = !["module","theorem"].includes(state.view);
    $("generated").disabled = state.view !== "theorem";
    $("clear-focus").disabled = !state.focus;
    $("empty").hidden = true; $("notice").textContent = "";
    const names = {overview:"Library overview",module:"Module imports",theorem:"Theorem dependencies",paper:"Paper entries"};
    $("breadcrumb").textContent = `FormalDP / ${state.view === "overview" ? "TOPICS" : state.view.toUpperCase()}`;
    $("graph-title").textContent = state.module ? short(state.module) : state.topic ? topicLabels[state.topic] || state.topic : names[state.view];
    $("edge-explanation").textContent = {overview:"Imports by topic", module:"Direct imports", theorem:"Blue for type references · Dashed for collapsed paths", paper:"Click a dashed edge to see its declaration path"}[state.view];
    const g = state.view === "overview" ? overviewGraph() : state.view === "module" ? moduleGraph() : state.view === "theorem" ? declarationGraph() : paperGraph();
    currentGraph = g;
    let ids = [], clipped = false;
    const maxNodes = state.limit === "all" ? Infinity : Number(state.limit);
    if (state.focus && g.map.has(state.focus)) {
      const result = neighborhood(g, [state.focus]); ids = [...result.chosen]; clipped = result.clipped;
      $("graph-title").textContent = g.map.get(state.focus).label || short(state.focus);
    } else if (state.focus) {
      $("notice").textContent = "Node unavailable. Check your scope or enable generated declarations.";
    } else if (state.view === "theorem" && !state.topic && !state.module) {
      $("empty").hidden = false; $("empty").textContent = "Search for a theorem or choose a topic to see its dependencies.";
    } else if (state.view === "paper" && !g.map.size) {
      $("empty").hidden = false;
      $("empty").textContent = "No paper entries in this scope. Explore the code in Modules or Theorems.";
    } else {
      ids = [...g.map.values()].filter(n => !n.external && (!state.topic || n.topic === state.topic) && (!state.module || n.module === state.module)).map(n => n.id);
      if (ids.length > maxNodes) { ids = ids.slice(0, maxNodes); clipped = true; }
    }
    draw(g, ids);
    if (clipped) $("notice").textContent = `Showing the first ${maxNodes} nodes. Set Nodes to All or select a specific result.`;
    if (state.focus && g.map.has(state.focus)) details(g.map.get(state.focus)); else welcome();
    search();
  }

  function welcome() {
    const panel = $("details"); panel.replaceChildren();
    panel.append(element("div", "READING THE GRAPH", "eyebrow"));
    const art = element("div", undefined, "empty-art"); for (let i=0;i<4;i++) art.append(element("i")); panel.append(art);
    panel.append(element("h2", "Trace a proof"), element("p", "Choose a topic or search for a theorem. Select a node to inspect its statement, dependencies and paper references.", "muted"));
    const visibleExamples = examples.filter(([,id]) => nodes.has(id) && allowed(nodes.get(id)));
    if (visibleExamples.length) {
      panel.append(element("h3", "Example proofs"));
      for (const [label,id] of visibleExamples) panel.append(button(label + " →", () => focus("theorem", id)));
    }
    const box = element("div", undefined, "hint-box");
    box.textContent = "Arrows point from a dependency to its user. The graph follows compiled Lean references. Each paper entry describes how the formal statements relate to the manuscript."; panel.append(box);
    panel.append(element("h3", "Current scope"));
    panel.append(element("p", `${countLabel(data.modules.filter(m => !m.aggregate && allowed(m)).length, "implementation module")}\n${data.nodes.filter(n => n.kind === "theorem" && !n.generated && allowed(n)).length} theorem declarations including projections\n${countLabel(data.papers.filter(allowed).length, "paper entry", "paper entries")}`));
    if (state.regime !== "all") panel.append(element("p", `${scopeLabel(state.regime)} includes the shared libraries. Select All topics to see cross-topic dependencies.`, "muted"));
    if (state.view === "paper") panel.append(element("p", "The ledger preserves its original labels and status text. Each edge requires a path between named theorems. Entries that only cite modules may have no edges.", "muted"));
  }

  function list(container, title, items, action, label = x => x.id, limit = 35) {
    container.append(element("h3", `${title} · ${items.length}`));
    const area = element("div");
    let displayed = 0;
    const append = () => {
      const end = Math.min(displayed + limit, items.length);
      for (; displayed < end; displayed++) {
        const item = items[displayed]; area.append(button(label(item), () => action(item)));
      }
      more.hidden = displayed >= items.length;
    };
    const more = button("Show more", append, "quiet"); container.append(area, more); append();
  }
  function details(n) {
    selected = n; const panel = $("details"); panel.replaceChildren();
    $("direction").disabled = $("depth").disabled = false;
    $("focus-hint").textContent = "Direction and depth apply to this node.";
    panel.append(element("div", n.view === "paper" ? "PAPER ENTRY" : n.view === "overview" ? "MATHEMATICAL TOPIC" : n.view === "module" ? "LEAN MODULE" : "LEAN DECLARATION", "eyebrow"));
    panel.append(element("h2", n.label || (n.view === "theorem" ? short(n.id) : n.id)));
    if (n.view === "overview") {
      panel.append(element("p", `${countLabel(n.count, "implementation module")}. Edges summarize direct imports.`));
      panel.append(button("Explore modules →", () => navigate({view:"module", topic:n.id, focus:""}), "quiet"));
      const ms = data.modules.filter(m => m.topic === n.id && !m.aggregate && allowed(m));
      list(panel, "Modules", ms, m => focus("module",m.id)); return;
    }
    if (n.view === "paper") {
      panel.append(element("span", paperStatus(n), `badge ${statusClass(n.status)}`));
      panel.append(element("p", `${scopeLabel(n.regime)} · ${n.section}`, "muted"));
      const actions = element("div", undefined, "detail-actions");
      actions.append(button("Focus graph", () => focus("paper",n.id), "quiet"), link("Source row ↗", sourceHref("notes/theorem-map.md",n.line))); panel.append(actions);
      for (const [k,v] of Object.entries(n.fields)) if (k !== "状态" && v.replaceAll("`", "") !== n.label) panel.append(element("h3", k), element("p", v));
      list(panel,"Referenced declarations",n.declarations.map(id => nodes.get(id)).filter(allowed),d => focus("theorem",d.id,{generated:d.generated || false}),d => d.id);
      list(panel,"Related modules",n.modules.map(id => modules.get(id)).filter(m => !m.aggregate && allowed(m)),m => focus("module",m.id));
      panel.append(element("p", "An entry can cite several declarations. Check the original row for the role of each result.", "muted")); return;
    }
    if (n.external) {
      panel.append(element("span", "External dependency", "badge pending"),element("p", n.id),element("p", `Module · ${n.module || n.id}`));
      panel.append(element("p", "External references stop at the boundary of this library.", "muted"));
      if ((n.module || n.id).startsWith("Mathlib.")) panel.append(link("Mathlib docs ↗", "https://leanprover-community.github.io/mathlib4_docs/" + (n.module || n.id).replaceAll(".","/") + ".html" + (n.module ? "#" + encodeURIComponent(n.id) : "")));
      return;
    }
    const actions = element("div", undefined, "detail-actions");
    panel.append(element("span", scopeLabel(n.regime), "badge pending"));
    actions.append(button("Dependencies", () => focus(n.view,n.id), "quiet"),button("Used by", () => focus(n.view,n.id,{direction:"users"}), "quiet"));
    if (n.view === "module") {
      actions.append(link("Source ↗", sourceHref(n.path))); panel.append(actions);
      panel.append(element("p", `${countLabel(n.count, "named declaration")} · ${topicLabels[n.topic] || n.topic}`,"muted"));
      actions.append(button("Browse declarations", () => navigate({view:"theorem",module:n.id,focus:"",topic:""}),"quiet"));
      list(panel,"Declarations",data.nodes.filter(d => d.module === n.id && !d.generated),d => focus("theorem",d.id),d => short(d.id));
    } else {
      panel.append(element("span",kindLabels[n.kind] || n.kind,"badge"));
      if (n.generated) panel.append(element("span","Generated","badge pending"));
      panel.append(element("p",n.id,"muted"));
      const path = modules.get(n.module).path;
      actions.append(link(n.line ? `Source · line ${n.line} ↗` : "Module source ↗",sourceHref(path,n.line || 1)));
      panel.append(actions,element("h3","Lean statement"),element("pre",n.statement));
      if (n.doc) panel.append(element("h3","Documentation"),element("p",n.doc));
      panel.append(button(n.module, () => focus("module",n.module)));
      const related = (paperForDecl.get(n.id) || []).filter(allowed);
      if (related.length) list(panel,"Paper entries",related,p => focus("paper",p.id),p => `${p.label} · ${paperStatus(p)}`);
    }
    if (currentGraph.map.has(n.id)) {
      const before = currentGraph.before.get(n.id).map(id => currentGraph.map.get(id));
      const after = currentGraph.after.get(n.id).map(id => currentGraph.map.get(id));
      list(panel,"Dependencies in scope",before,d => focus(d.view,d.id),d => d.id);
      list(panel,"Users in scope",after,d => focus(d.view,d.id),d => d.id);
    }
  }

  function search() {
    const q = $("search").value.trim().toLowerCase();
    const results = $("search-results"); results.replaceChildren(); $("browse").hidden = !!q;
    if (!q) return;
    const terms = q.split(/\s+/);
    let matches = [];
    const pools = [data.nodes.filter(n => state.generated || !n.generated),data.modules.filter(m => !m.aggregate),data.papers].map(pool => pool.filter(allowed));
    for (const [i,pool] of pools.entries()) for (const n of pool) {
      const text = `${n.id} ${n.label || ""} ${n.module || ""} ${n.section || ""}`.toLowerCase();
      if (terms.every(t => text.includes(t))) matches.push({n,view:["theorem","module","paper"][i],score:(n.id.toLowerCase() === q || short(n.id).toLowerCase() === q ? 0 : 1)});
    }
    matches.sort((a,b) => a.score-b.score || a.n.id.localeCompare(b.n.id));
    results.append(element("p",`${countLabel(matches.length, "match", "matches")}${matches.length > 60 ? " · first 60 shown" : ""}`,"muted"));
    for (const {n,view} of matches.slice(0,60)) {
      const b = button(n.label || (view === "theorem" ? short(n.id) : n.id),() => {
        $("search").value=""; focus(view,n.id,{generated:n.generated || false});
      },"search-result");
      b.append(element("small",view === "paper" ? `${n.section} · ${paperStatus(n)}` : n.module || "Module")); results.append(b);
    }
  }

  cy.on("tap","node",event => {
    const n = currentGraph.map.get(event.target.id()); if (n) details(n);
    cy.elements().removeClass("dim highlight");
    const neighborhood = event.target.closedNeighborhood(); cy.elements().difference(neighborhood).addClass("dim"); neighborhood.edges().addClass("highlight");
  });
  cy.on("dbltap","node",event => {
    const n = currentGraph.map.get(event.target.id()); if (!n || n.external) return;
    if (n.view === "overview") navigate({view:"module",topic:n.id,focus:""}); else focus(n.view,n.id);
  });
  cy.on("tap",event => { if (event.target === cy) cy.elements().removeClass("dim highlight"); });
  cy.on("tap","edge",event => {
    const e = event.target.data();
    if (!e.witness) return;
    const panel = $("details"); panel.replaceChildren(element("div","VERIFIED REFERENCE PATH","eyebrow"),element("h2","Dependency path"),element("p","Lean references connect these declarations in the compiled library."));
    list(panel,"Dependency → User",e.witness.map(id => nodes.get(id)),n => focus("theorem",n.id,{generated:n.generated || false}),n => n.id);
  });
  document.querySelectorAll("[data-view]").forEach(b => b.addEventListener("click",() => navigate({view:b.dataset.view,focus:"",topic:"",module:""})));
  for (const key of ["direction","depth"]) $(key).addEventListener("change",() => {
    if (!selected) return;
    navigate({[key]:$(key).value, focus:selected.id});
  });
  $("limit").addEventListener("change",() => navigate({limit:$("limit").value}));
  for (const key of ["external","generated"]) $(key).addEventListener("change",() => navigate({[key]:$(key).checked}));
  $("clear-focus").addEventListener("click",() => navigate({focus:""}));
  $("regime").addEventListener("change",() => navigate({regime:$("regime").value,focus:"",module:"",topic:""}));
  $("fit").addEventListener("click",() => cy.fit(undefined,35));
  for (const [id,factor] of [["zoom-in",1.25],["zoom-out",.8]]) $(id).addEventListener("click",() => cy.zoom({level:cy.zoom()*factor,renderedPosition:{x:cy.width()/2,y:cy.height()/2}}));
  $("share").addEventListener("click",async () => {
    const url = new URL(location.href);
    if (selected && selected.view !== "overview") {
      const p = new URLSearchParams(url.hash.slice(1));p.set("view",selected.view);p.set("focus",selected.id);url.hash=p.toString();
    }
    const offline = url.protocol === "file:";
    const link = offline ? "index.html" + url.hash : url.href;
    try {
      await navigator.clipboard.writeText(link);
      $("share").textContent = offline ? "Relative link ✓" : "Copied ✓";
      setTimeout(() => $("share").textContent = "Copy link ↗", 1800);
    } catch {
      window.prompt(offline ? "Copy this relative link" : "Copy this link", link);
    }
  });
  $("search").addEventListener("input",() => { clearTimeout(searchTimer);searchTimer=setTimeout(search,120); });
  function renderTopics() {
    $("topics").replaceChildren(); let count = 0;
    for (const t of topics) {
    const total = data.modules.filter(m => m.topic === t && !m.aggregate && allowed(m)).length;
    if (!total) continue; count++;
    const b = button("",() => navigate({view:state.view === "theorem" ? "theorem" : "module",topic:t,focus:"",module:""}),"topic-button");
    const dot = element("span",undefined,"dot");dot.style.background=colors[t];
    b.append(dot,element("span",topicLabels[t] || t),element("small",String(total))); $("topics").append(b);
    }
    $("topic-count").textContent=String(count);
  }
  const stamp = element("details");stamp.append(element("summary",`Snapshot · ${new Date(data.meta.generatedAt).toLocaleDateString("en-GB")}`));
  stamp.append(element("div",`${data.meta.lean}`),element("div",`Mathlib ${data.meta.mathlib.slice(0,10)}${data.meta.mathlibDirty ? " · local changes" : ""}`),element("div",`Source hash ${data.meta.sourceHash.slice(0,16)}`),element("div","Refresh with python scripts/build_proof_graph.py"));
  $("snapshot").append(stamp);
  window.addEventListener("hashchange",render);
  window.addEventListener("resize",() => {
    cy.resize();
    cy.fit(undefined, 24);
  });
  render();
})();
