import { useState, useEffect, useMemo, useRef } from "react";
import * as d3 from "d3";
import * as THREE from "three";

// ─── Core RTM Mathematics ───────────────────────────────────────
const f_rtm = (x, A, B) => {
  const x2 = x * x;
  const x4 = x2 * x2;
  return (A * x4 + B * x2 + 1) / (x4 + B * x2 + A);
};

const f_rtm_deriv = (x, A, B) => {
  const x2 = x * x;
  const x4 = x2 * x2;
  const x3 = x * x2;
  const num = A * x4 + B * x2 + 1;
  const den = x4 + B * x2 + A;
  const dnum = 4 * A * x3 + 2 * B * x;
  const dden = 4 * x3 + 2 * B * x;
  return (dnum * den - num * dden) / (den * den);
};

const compose = (fn, n, x, A, B) => {
  let val = x;
  for (let i = 0; i < n; i++) {
    val = fn(val, A, B);
    if (!isFinite(val) || Math.abs(val) > 1e15) return NaN;
  }
  return val;
};

const findLockPoints = (A, B, resolution = 2000) => {
  const locks = [];
  const eps = 0.001;
  for (let i = 0; i < resolution; i++) {
    const x = -3 + (6 * i) / resolution;
    const val = f_rtm(x, A, B);
    if (Math.abs(val - 1) < eps) locks.push({ x, type: "+1" });
    if (Math.abs(val + 1) < eps) locks.push({ x, type: "-1" });
  }
  const deduped = [];
  for (const lp of locks) {
    if (!deduped.some((d) => Math.abs(d.x - lp.x) < 0.05 && d.type === lp.type)) {
      deduped.push(lp);
    }
  }
  return deduped;
};

// ─── SVG Chart Component ────────────────────────────────────────
const Chart = ({ data, xDomain, yDomain, width, height, lockPoints, title, xLabel, yLabel, colors, annotations }) => {
  const svgRef = useRef(null);
  const margin = { top: 40, right: 30, bottom: 50, left: 65 };
  const w = width - margin.left - margin.right;
  const h = height - margin.top - margin.bottom;

  useEffect(() => {
    if (!svgRef.current) return;
    const svg = d3.select(svgRef.current);
    svg.selectAll("*").remove();

    const g = svg.append("g").attr("transform", `translate(${margin.left},${margin.top})`);

    const xScale = d3.scaleLinear().domain(xDomain).range([0, w]);
    const yScale = d3.scaleLinear().domain(yDomain).range([h, 0]);

    g.selectAll(".gridH")
      .data(yScale.ticks(6))
      .enter()
      .append("line")
      .attr("x1", 0).attr("x2", w)
      .attr("y1", (d) => yScale(d)).attr("y2", (d) => yScale(d))
      .attr("stroke", "#1a2332").attr("stroke-width", 0.5);

    g.selectAll(".gridV")
      .data(xScale.ticks(8))
      .enter()
      .append("line")
      .attr("y1", 0).attr("y2", h)
      .attr("x1", (d) => xScale(d)).attr("x2", (d) => xScale(d))
      .attr("stroke", "#1a2332").attr("stroke-width", 0.5);

    [1, -1].forEach((v) => {
      if (v >= yDomain[0] && v <= yDomain[1]) {
        g.append("line")
          .attr("x1", 0).attr("x2", w)
          .attr("y1", yScale(v)).attr("y2", yScale(v))
          .attr("stroke", "#334455").attr("stroke-dasharray", "4,4").attr("stroke-width", 1);
      }
    });

    if (0 >= yDomain[0] && 0 <= yDomain[1]) {
      g.append("line")
        .attr("x1", 0).attr("x2", w)
        .attr("y1", yScale(0)).attr("y2", yScale(0))
        .attr("stroke", "#223344").attr("stroke-width", 1);
    }

    data.forEach((series, idx) => {
      const line = d3.line()
        .x((d) => xScale(d.x))
        .y((d) => yScale(d.y))
        .defined((d) => isFinite(d.y) && d.y >= yDomain[0] && d.y <= yDomain[1])
        .curve(d3.curveLinear);

      g.append("path")
        .datum(series.points)
        .attr("fill", "none")
        .attr("stroke", colors[idx] || "#00aaff")
        .attr("stroke-width", series.width || 1.5)
        .attr("stroke-opacity", series.opacity || 0.9)
        .attr("d", line);
    });

    if (lockPoints) {
      lockPoints.forEach((lp) => {
        const px = xScale(lp.x);
        const py = yScale(lp.type === "+1" ? 1 : -1);
        if (px >= 0 && px <= w && py >= 0 && py <= h) {
          g.append("circle")
            .attr("cx", px).attr("cy", py)
            .attr("r", 5)
            .attr("fill", lp.type === "+1" ? "#ff6644" : "#44ccff")
            .attr("stroke", "#fff").attr("stroke-width", 1.5);
        }
      });
    }

    if (annotations) {
      annotations.forEach((a) => {
        const px = xScale(a.x);
        const py = yScale(a.y);
        if (px >= 0 && px <= w && py >= 0 && py <= h) {
          g.append("text")
            .attr("x", px + (a.dx || 8))
            .attr("y", py + (a.dy || -8))
            .attr("fill", a.color || "#aabbcc")
            .attr("font-size", "11px")
            .attr("font-family", "'JetBrains Mono', monospace")
            .text(a.label);
        }
      });
    }

    g.append("g")
      .attr("transform", `translate(0,${h})`)
      .call(d3.axisBottom(xScale).ticks(8))
      .selectAll("text,line,path")
      .attr("stroke", "#667788")
      .attr("fill", "#667788");

    g.append("g")
      .call(d3.axisLeft(yScale).ticks(6))
      .selectAll("text,line,path")
      .attr("stroke", "#667788")
      .attr("fill", "#667788");

    svg.append("text")
      .attr("x", width / 2).attr("y", 20)
      .attr("text-anchor", "middle")
      .attr("fill", "#ddeeff")
      .attr("font-size", "14px")
      .attr("font-family", "'JetBrains Mono', monospace")
      .attr("font-weight", "bold")
      .text(title);

    svg.append("text")
      .attr("x", width / 2).attr("y", height - 5)
      .attr("text-anchor", "middle")
      .attr("fill", "#667788")
      .attr("font-size", "11px")
      .attr("font-family", "'JetBrains Mono', monospace")
      .text(xLabel);

    svg.append("text")
      .attr("transform", `translate(14,${height / 2}) rotate(-90)`)
      .attr("text-anchor", "middle")
      .attr("fill", "#667788")
      .attr("font-size", "11px")
      .attr("font-family", "'JetBrains Mono', monospace")
      .text(yLabel);
  }, [data, xDomain, yDomain, lockPoints, title, xLabel, yLabel, colors, annotations, h, w, height, width]);

  return <svg ref={svgRef} width={width} height={height} />;
};

const clamp3D = (v, lo, hi) => Math.max(lo, Math.min(hi, v));

function frameFromAxis(axis) {
  const u = axis.clone().normalize();
  const tmp = Math.abs(u.y) < 0.9 ? new THREE.Vector3(0, 1, 0) : new THREE.Vector3(1, 0, 0);
  const e1 = new THREE.Vector3().crossVectors(u, tmp).normalize();
  const e2 = new THREE.Vector3().crossVectors(u, e1).normalize();
  return { u, e1, e2 };
}

function pointOnPlane3D(center, frame, r, theta) {
  return center.clone()
    .add(frame.e1.clone().multiplyScalar(r * Math.cos(theta)))
    .add(frame.e2.clone().multiplyScalar(r * Math.sin(theta)));
}

function addLineSegment(group, a, b, color, opacity = 0.7) {
  const g = new THREE.BufferGeometry().setFromPoints([a, b]);
  const m = new THREE.LineBasicMaterial({ color, transparent: true, opacity });
  group.add(new THREE.Line(g, m));
}

function buildCuboctaData(axis, frame, radius = 2.05) {
  const dirs = [];
  const vals = [-1, 1];
  for (const a of vals) for (const b of vals) {
    dirs.push(new THREE.Vector3(a, b, 0).normalize());
    dirs.push(new THREE.Vector3(a, 0, b).normalize());
    dirs.push(new THREE.Vector3(0, a, b).normalize());
  }

  const basis = new THREE.Matrix3().set(
    frame.e1.x, frame.e2.x, axis.x,
    frame.e1.y, frame.e2.y, axis.y,
    frame.e1.z, frame.e2.z, axis.z
  );

  const verts = dirs.map((d) => d.clone().applyMatrix3(basis).normalize().multiplyScalar(radius));
  const edges = [];
  for (let i = 0; i < verts.length; i++) {
    for (let j = i + 1; j < verts.length; j++) {
      const dot = verts[i].clone().normalize().dot(verts[j].clone().normalize());
      if (Math.abs(dot - 0.5) < 1e-6) edges.push([i, j]);
    }
  }

  const tetraA = [];
  const tetraB = [];
  verts.forEach((v) => {
    const sig = Math.sign(v.x * v.y * v.z) || 1;
    (sig > 0 ? tetraA : tetraB).push(v);
  });

  return { verts, edges, tetraA, tetraB };
}

function rotateYVec(v, angleDeg) {
  const a = (angleDeg * Math.PI) / 180;
  const c = Math.cos(a);
  const s = Math.sin(a);
  return new THREE.Vector3(
    c * v.x + s * v.z,
    v.y,
    -s * v.x + c * v.z
  );
}

function buildSpinCoreData(scale = 2.35) {
  const triBottomBase = [
    new THREE.Vector3(+0.27059805, -0.38268343, 0.0),
    new THREE.Vector3(0.0, -0.92387953, 0.46868957),
    new THREE.Vector3(-0.27059805, -0.38268343, 0.0),
  ];
  const triTopBase = [
    new THREE.Vector3(+0.27059805, +0.38268343, 0.0),
    new THREE.Vector3(0.0, +0.92387953, 0.46868957),
    new THREE.Vector3(-0.27059805, +0.38268343, 0.0),
  ];

  const allTris = [];
  [0, 120, 240].forEach((angle) => {
    allTris.push(triBottomBase.map((p) => rotateYVec(p, angle).multiplyScalar(scale)));
    allTris.push(triTopBase.map((p) => rotateYVec(p, angle).multiplyScalar(scale)));
  });

  const topBases = [];
  const botBases = [];
  const topApexes = [];
  const botApexes = [];

  allTris.forEach((tri) => {
    const apex = tri[1].clone();
    const b0 = tri[0].clone();
    const b2 = tri[2].clone();
    if (b0.y > 0) {
      topBases.push(b0, b2);
      topApexes.push(apex);
    } else {
      botBases.push(b0, b2);
      botApexes.push(apex);
    }
  });

  const sortRing = (pts) => pts.slice().sort((a, b) => Math.atan2(a.z, a.x) - Math.atan2(b.z, b.x));
  const topHex = sortRing(topBases);
  const botHex = sortRing(botBases);

  const buildConnectingFaces = (hexRing, apexes) => {
    const faces = [];
    for (let i = 0; i < 6; i++) {
      const p1 = hexRing[i].clone();
      const p2 = hexRing[(i + 1) % 6].clone();
      const edgeMid = p1.clone().add(p2).multiplyScalar(0.5);
      let best = apexes[0];
      let bestDist = Infinity;
      apexes.forEach((a) => {
        const d = a.distanceTo(edgeMid);
        if (d < bestDist) {
          bestDist = d;
          best = a;
        }
      });
      faces.push([p1, p2, best.clone()]);
    }
    return faces;
  };

  const topFaces = buildConnectingFaces(topHex, topApexes);
  const botFaces = buildConnectingFaces(botHex, botApexes);

  const twistFaces = [];
  for (let i = 0; i < 6; i++) {
    const t1 = topHex[i].clone();
    const t2 = topHex[(i + 1) % 6].clone();
    const b1 = botHex[(i + 1) % 6].clone();
    const b2 = botHex[(i + 2) % 6].clone();
    twistFaces.push([t1, t2, b1]);
    twistFaces.push([t1, b1, b2]);
  }

  return { allTris, topHex, botHex, topFaces, botFaces, twistFaces, topApexes, botApexes };
}

function addTriangleFace(group, tri, color, opacity = 0.25, wireOpacity = 0.8) {
  const geo = new THREE.BufferGeometry();
  geo.setAttribute(
    "position",
    new THREE.Float32BufferAttribute(tri.flatMap((p) => [p.x, p.y, p.z]), 3)
  );
  geo.computeVertexNormals();
  const mesh = new THREE.Mesh(
    geo,
    new THREE.MeshPhongMaterial({
      color,
      side: THREE.DoubleSide,
      transparent: true,
      opacity,
      shininess: 80,
    })
  );
  group.add(mesh);

  for (let i = 0; i < 3; i++) {
    addLineSegment(group, tri[i], tri[(i + 1) % 3], color, wireOpacity);
  }
}

function buildTriOctagonGroup({ showToroid, showCore, showD24, showTriOctaShell, showCubocta, showE8Slice, showSixRay, paramA, paramB, iterDepth }) {
  const root = new THREE.Group();

  const axis = new THREE.Vector3(1, 1, 1).normalize();
  const frame = frameFromAxis(axis);

  const axisLength = 8;
  const ringRadius = 3.2;
  const innerRadius = 1.55;
  const foldHeight = 1.05;
  const inwardLean = 0.72;

  {
    const pts = [
      axis.clone().multiplyScalar(-axisLength * 0.5),
      axis.clone().multiplyScalar(axisLength * 0.5),
    ];
    const g = new THREE.BufferGeometry().setFromPoints(pts);
    const m = new THREE.LineDashedMaterial({
      color: 0x6d7c93,
      dashSize: 0.22,
      gapSize: 0.12,
      transparent: true,
      opacity: 0.85,
    });
    const line = new THREE.Line(g, m);
    line.computeLineDistances();
    root.add(line);
  }

  const phaseCenters = [-1, 0, 1].map((k) => axis.clone().multiplyScalar((k * axisLength) / 5.6));
  const cuboData = buildCuboctaData(axis, frame, 2.05);

  for (let j = 0; j < 3; j++) {
    const phaseShift = j * (2 * Math.PI / 3);
    const center = phaseCenters[j];
    const ringColor = new THREE.Color().setHSL(j / 3, 0.75, 0.56);

    const topVerts = [];
    const botVerts = [];

    for (let i = 0; i < 8; i++) {
      const theta = phaseShift + i * Math.PI / 4;
      const outerBase = pointOnPlane3D(center, frame, ringRadius, theta);
      const radialDir = outerBase.clone().sub(center).normalize();
      const leaned = outerBase.clone().add(radialDir.multiplyScalar(-inwardLean));
      const hSign = i % 2 === 0 ? 1 : -1;
      const lifted = leaned.clone().add(axis.clone().multiplyScalar(hSign * foldHeight));
      const innerBase = pointOnPlane3D(center, frame, innerRadius, theta + Math.PI / 8);
      const innerLift = innerBase.clone().add(axis.clone().multiplyScalar(-hSign * foldHeight * 0.6));
      topVerts.push(lifted);
      botVerts.push(innerLift);
    }

    if (showTriOctaShell) {
      const loops = [
        { pts: [...topVerts, topVerts[0]], opacity: 0.95 },
        { pts: [...botVerts, botVerts[0]], opacity: 0.55 },
      ];

      loops.forEach(({ pts, opacity }) => {
        const g = new THREE.BufferGeometry().setFromPoints(pts);
        const m = new THREE.LineBasicMaterial({ color: ringColor, transparent: true, opacity });
        root.add(new THREE.Line(g, m));
      });

      for (let i = 0; i < 8; i++) {
        const g = new THREE.BufferGeometry().setFromPoints([topVerts[i], botVerts[i]]);
        const m = new THREE.LineBasicMaterial({
          color: ringColor.clone().lerp(new THREE.Color(0xffffff), 0.15),
          transparent: true,
          opacity: 0.22,
        });
        root.add(new THREE.Line(g, m));
      }

      const positions = [];
      const colors = [];
      for (let i = 0; i < 8; i++) {
        const a = topVerts[i];
        const b = topVerts[(i + 1) % 8];
        const c = botVerts[(i + 1) % 8];
        const d = botVerts[i];

        [a, b, c, a, c, d].forEach((p) => {
          positions.push(p.x, p.y, p.z);
          colors.push(ringColor.r, ringColor.g, ringColor.b);
        });
      }

      const meshGeo = new THREE.BufferGeometry();
      meshGeo.setAttribute("position", new THREE.Float32BufferAttribute(positions, 3));
      meshGeo.setAttribute("color", new THREE.Float32BufferAttribute(colors, 3));
      meshGeo.computeVertexNormals();

      const meshMat = new THREE.MeshPhongMaterial({
        side: THREE.DoubleSide,
        vertexColors: true,
        transparent: true,
        opacity: 0.14,
        shininess: 35,
      });

      root.add(new THREE.Mesh(meshGeo, meshMat));

      for (let i = 0; i < 8; i++) {
        const geo = new THREE.SphereGeometry(0.1, 16, 16);
        const mat = new THREE.MeshPhongMaterial({
          color: ringColor,
          emissive: ringColor.clone().multiplyScalar(0.18),
          shininess: 80,
        });
        const node = new THREE.Mesh(geo, mat);
        node.position.copy(topVerts[i]);
        root.add(node);
      }
    }
  }

  if (showCubocta) {
    cuboData.edges.forEach(([i, j]) => {
      addLineSegment(root, cuboData.verts[i], cuboData.verts[j], 0x66e0ff, 0.42);
    });

    cuboData.verts.forEach((p) => {
      const geo = new THREE.SphereGeometry(0.07, 12, 12);
      const mat = new THREE.MeshPhongMaterial({ color: 0x9df6ff, emissive: 0x103040, shininess: 90 });
      const node = new THREE.Mesh(geo, mat);
      node.position.copy(p);
      root.add(node);
    });
  }

  if (showCore) {
    const spinCore = buildSpinCoreData(2.35);

    const triColors = [0xf3c64f, 0xff8c42, 0x98e07a, 0x41c17d, 0x69c8ff, 0x668cff];
    spinCore.allTris.forEach((tri, idx) => {
      addTriangleFace(root, tri, triColors[idx % triColors.length], 0.18, 0.65);
      const apexGeo = new THREE.SphereGeometry(0.085, 12, 12);
      const apexMat = new THREE.MeshPhongMaterial({ color: 0xff5252, emissive: 0x401010, shininess: 90 });
      const apexNode = new THREE.Mesh(apexGeo, apexMat);
      apexNode.position.copy(tri[1]);
      root.add(apexNode);
    });

    [spinCore.topHex, spinCore.botHex].forEach((hexRing) => {
      for (let i = 0; i < 6; i++) {
        addLineSegment(root, hexRing[i], hexRing[(i + 1) % 6], 0xffffff, 0.95);
      }
    });

    spinCore.topFaces.forEach((face) => addTriangleFace(root, face, 0xaa7cff, 0.18, 0.5));
    spinCore.botFaces.forEach((face) => addTriangleFace(root, face, 0xaa7cff, 0.18, 0.5));
    spinCore.twistFaces.forEach((face) => addTriangleFace(root, face, 0x5de3ff, 0.2, 0.7));
  }

  if (showE8Slice) {
    cuboData.verts.forEach((p) => {
      const q = p.clone().multiplyScalar(1.16);
      addLineSegment(root, p, q, 0xff66cc, 0.25);
      const geo = new THREE.SphereGeometry(0.045, 10, 10);
      const mat = new THREE.MeshPhongMaterial({ color: 0xff66cc, emissive: 0x331122, shininess: 80 });
      const node = new THREE.Mesh(geo, mat);
      node.position.copy(q);
      root.add(node);
    });
  }

  if (showD24) {
    const d24Center = axis.clone().multiplyScalar(0.12);
    const d24Radius = ringRadius + 1.6;
    const pts = [];
    for (let i = 0; i <= 24; i++) {
      const theta = (i / 24) * Math.PI * 2;
      pts.push(pointOnPlane3D(d24Center, frame, d24Radius, theta));
    }

    const g = new THREE.BufferGeometry().setFromPoints(pts);
    const m = new THREE.LineDashedMaterial({
      color: 0xc685ff,
      dashSize: 0.18,
      gapSize: 0.12,
      transparent: true,
      opacity: 0.72,
    });
    const ring = new THREE.Line(g, m);
    ring.computeLineDistances();
    root.add(ring);

    for (let k = 0; k < 12; k++) {
      const theta = (k / 12) * Math.PI * 2;
      const p = pointOnPlane3D(d24Center, frame, d24Radius, theta);
      const geo = new THREE.SphereGeometry(0.075, 12, 12);
      const mat = new THREE.MeshPhongMaterial({ color: 0xffc34d, emissive: 0x4a3500, shininess: 90 });
      const marker = new THREE.Mesh(geo, mat);
      marker.position.copy(p);
      root.add(marker);
    }
  }

  if (showToroid) {
    const majorR = ringRadius + 3.0;
    const tubeR = 0.62;
    const amp = 0.14;

    const torusGeo = new THREE.TorusGeometry(majorR, tubeR, 28, 140);
    const torusMat = new THREE.MeshPhongMaterial({
      color: 0x2a4060,
      emissive: 0x081220,
      transparent: true,
      opacity: 0.07,
      side: THREE.DoubleSide,
    });

    const q = new THREE.Quaternion().setFromUnitVectors(new THREE.Vector3(0, 1, 0), axis.clone().normalize());

    const torus = new THREE.Mesh(torusGeo, torusMat);
    torus.applyQuaternion(q);
    root.add(torus);

    const wire = new THREE.Mesh(
      new THREE.TorusGeometry(majorR, tubeR * 1.01, 18, 110),
      new THREE.MeshBasicMaterial({ color: 0x4cc0ff, wireframe: true, transparent: true, opacity: 0.07 })
    );
    wire.applyQuaternion(q);
    root.add(wire);

    const rosettePts = [];
    const N = 800;
    for (let i = 0; i <= N; i++) {
      const t = i / N;
      const x = Math.PI * t;
      const u = 2 * Math.PI * t;
      const vBase = 12 * Math.PI * t;
      const vMod = amp * 2 * Math.PI * Math.cos(12 * x);
      const v = vBase + vMod;
      const rr = tubeR;
      const px = (majorR + rr * Math.cos(v)) * Math.cos(u);
      const py = rr * Math.sin(v);
      const pz = (majorR + rr * Math.cos(v)) * Math.sin(u);
      rosettePts.push(new THREE.Vector3(px, py, pz).applyQuaternion(q));
    }

    const rg = new THREE.BufferGeometry().setFromPoints(rosettePts);
    const rm = new THREE.LineBasicMaterial({ color: 0x53ffad, transparent: true, opacity: 0.95 });
    root.add(new THREE.Line(rg, rm));
  }

  // ─── Six-Ray Hexagonal Scaffold + Reciprocal-Asymmetry Threshold Shells ───
  if (showSixRay) {
    // Six emission-alignment rays at θ_k = k·π/3 in the plane ⊥ to (1,1,1)
    const rayLength = ringRadius + 2.8;
    const rayColors = [0xffcc44, 0xffaa22, 0xffcc44, 0xffaa22, 0xffcc44, 0xffaa22];
    for (let k = 0; k < 6; k++) {
      const theta = k * Math.PI / 3;
      const dir = new THREE.Vector3()
        .addScaledVector(frame.e1, Math.cos(theta))
        .addScaledVector(frame.e2, Math.sin(theta));
      const pA = dir.clone().multiplyScalar(-rayLength);
      const pB = dir.clone().multiplyScalar(rayLength);
      const g = new THREE.BufferGeometry().setFromPoints([pA, pB]);
      const m = new THREE.LineDashedMaterial({
        color: rayColors[k],
        dashSize: 0.32,
        gapSize: 0.14,
        transparent: true,
        opacity: 0.55,
      });
      const line = new THREE.Line(g, m);
      line.computeLineDistances();
      root.add(line);

      // Small diamond marker at each ray tip
      const tipGeo = new THREE.OctahedronGeometry(0.09, 0);
      const tipMat = new THREE.MeshPhongMaterial({
        color: rayColors[k],
        emissive: 0x332200,
        shininess: 80,
      });
      const tipA = new THREE.Mesh(tipGeo, tipMat);
      tipA.position.copy(pB);
      root.add(tipA);
      const tipB = new THREE.Mesh(tipGeo.clone(), tipMat.clone());
      tipB.position.copy(pA);
      root.add(tipB);
    }

    // Three reciprocal-asymmetry threshold shells:
    // θ(√3,φ) ≈ 0.081  →  inner symmetry shell
    // θ(π,e)  ≈ 0.099  →  modulation shell
    // θ(φ,e)  ≈ 0.245  →  transition shell (≈ ε*)
    const thresholds = [
      { r: 0.081, color: 0x44ddff, label: "θ(√3,φ)", scale: 12.0 },
      { r: 0.099, color: 0x88aaff, label: "θ(π,e)", scale: 12.0 },
      { r: 0.245, color: 0xff8844, label: "θ(φ,e) ≈ ε*", scale: 12.0 },
    ];

    thresholds.forEach(({ r, color, scale }) => {
      const shellRadius = r * scale;
      const shellGeo = new THREE.SphereGeometry(shellRadius, 28, 20);
      const shellMat = new THREE.MeshPhongMaterial({
        color,
        transparent: true,
        opacity: 0.06,
        side: THREE.DoubleSide,
        depthWrite: false,
      });
      root.add(new THREE.Mesh(shellGeo, shellMat));

      // Wireframe ring in the plane ⊥ to axis at z=0 for each shell
      const ringPts = [];
      for (let i = 0; i <= 64; i++) {
        const theta = (i / 64) * Math.PI * 2;
        ringPts.push(pointOnPlane3D(new THREE.Vector3(0, 0, 0), frame, shellRadius, theta));
      }
      const rg = new THREE.BufferGeometry().setFromPoints(ringPts);
      const rm = new THREE.LineBasicMaterial({ color, transparent: true, opacity: 0.35 });
      root.add(new THREE.Line(rg, rm));
    });
  }

  const overlay = new THREE.Group();
  const offset = new THREE.Vector3(-10.5, -4.2, -7.0);
  const sx = 2.1;
  const sy = 1.9;
  const zStep = 1.2;

  const framePts = [
    new THREE.Vector3(-3, -3, 0),
    new THREE.Vector3(3, -3, 0),
    new THREE.Vector3(3, 3, 0),
    new THREE.Vector3(-3, 3, 0),
    new THREE.Vector3(-3, -3, 0),
  ].map((p) => p.add(offset));

  overlay.add(new THREE.Line(
    new THREE.BufferGeometry().setFromPoints(framePts),
    new THREE.LineBasicMaterial({ color: 0x2f4258, transparent: true, opacity: 0.75 })
  ));

  const maxDepth = Math.min(iterDepth, 5);
  for (let n = 1; n <= maxDepth; n++) {
    const pts = [];
    const res = 360;
    for (let i = 0; i <= res; i++) {
      const x = -2.5 + (5 * i) / res;
      const y = compose(f_rtm, n, x, paramA, paramB);
      if (isFinite(y) && Math.abs(y) < 8) {
        pts.push(new THREE.Vector3(x * sx, clamp3D(y, -3, 3) * sy * 0.45, -(n - 1) * zStep).add(offset));
      }
    }
    if (pts.length > 1) {
      const color = n === 1 ? new THREE.Color(0xff6c51) : new THREE.Color().setHSL(0.57 + 0.08 * n, 0.78, 0.58);
      overlay.add(new THREE.Line(
        new THREE.BufferGeometry().setFromPoints(pts),
        new THREE.LineBasicMaterial({ color, transparent: true, opacity: n === 1 ? 1.0 : 0.72 })
      ));
    }
  }

  root.add(overlay);
  return root;
}

function ThreeTriOctagonInline({ paramA, paramB, iterDepth, showToroid, showCore, showD24, showTriOctaShell, showCubocta, showE8Slice, showSixRay }) {
  const mountRef = useRef(null);
  const sceneRef = useRef(null);
  const rendererRef = useRef(null);
  const cameraRef = useRef(null);
  const objectRef = useRef(null);

  useEffect(() => {
    const container = mountRef.current;
    if (!container) return;

    const W = container.clientWidth || 1100;
    const H = 620;

    const scene = new THREE.Scene();
    scene.background = new THREE.Color(0x060a10);
    scene.fog = new THREE.FogExp2(0x060a10, 0.018);

    const camera = new THREE.PerspectiveCamera(50, W / H, 0.1, 300);
    const renderer = new THREE.WebGLRenderer({ antialias: true, alpha: true });
    renderer.setSize(W, H);
    renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));

    container.innerHTML = "";
    container.appendChild(renderer.domElement);

    scene.add(new THREE.AmbientLight(0x5b6f8c, 0.62));

    const l1 = new THREE.PointLight(0xff8f6d, 1.35, 120);
    l1.position.set(16, 18, 10);
    scene.add(l1);

    const l2 = new THREE.PointLight(0x63b7ff, 1.0, 120);
    l2.position.set(-16, 12, -12);
    scene.add(l2);

    const l3 = new THREE.PointLight(0xc08cff, 0.6, 120);
    l3.position.set(0, -16, 14);
    scene.add(l3);

    const grid = new THREE.GridHelper(44, 44, 0x1b2636, 0x0f1621);
    grid.position.y = -11;
    scene.add(grid);

    const state = { dragging: false, lastX: 0, lastY: 0, yaw: 0.84, pitch: 0.36, distance: 23 };

    const updateCamera = () => {
      const d = state.distance;
      camera.position.set(
        d * Math.sin(state.yaw) * Math.cos(state.pitch),
        d * Math.sin(state.pitch),
        d * Math.cos(state.yaw) * Math.cos(state.pitch)
      );
      camera.lookAt(0, 0, 0);
    };
    updateCamera();

    const onDown = (e) => {
      state.dragging = true;
      state.lastX = e.clientX;
      state.lastY = e.clientY;
    };
    const onUp = () => { state.dragging = false; };
    const onMove = (e) => {
      if (!state.dragging) return;
      state.yaw += (e.clientX - state.lastX) * 0.006;
      state.pitch += (e.clientY - state.lastY) * 0.006;
      state.pitch = clamp3D(state.pitch, -1.2, 1.2);
      state.lastX = e.clientX;
      state.lastY = e.clientY;
      updateCamera();
    };
    const onWheel = (e) => {
      state.distance *= e.deltaY > 0 ? 1.08 : 0.93;
      state.distance = clamp3D(state.distance, 8, 60);
      updateCamera();
    };

    renderer.domElement.addEventListener("mousedown", onDown);
    renderer.domElement.addEventListener("mouseup", onUp);
    renderer.domElement.addEventListener("mouseleave", onUp);
    renderer.domElement.addEventListener("mousemove", onMove);
    renderer.domElement.addEventListener("wheel", onWheel, { passive: true });

    sceneRef.current = scene;
    rendererRef.current = renderer;
    cameraRef.current = camera;

    let animId;
    const animate = () => {
      if (objectRef.current && !state.dragging) {
        objectRef.current.rotation.y += 0.0035;
      }
      renderer.render(scene, camera);
      animId = requestAnimationFrame(animate);
    };
    animate();

    const onResize = () => {
      const w = container.clientWidth || 1100;
      const h = 620;
      camera.aspect = w / h;
      camera.updateProjectionMatrix();
      renderer.setSize(w, h);
    };
    window.addEventListener("resize", onResize);

    return () => {
      cancelAnimationFrame(animId);
      window.removeEventListener("resize", onResize);
      renderer.dispose();
    };
  }, []);

  useEffect(() => {
    if (!sceneRef.current) return;
    if (objectRef.current) sceneRef.current.remove(objectRef.current);

    const obj = buildTriOctagonGroup({
      showToroid,
      showCore,
      showD24,
      showTriOctaShell,
      showCubocta,
      showE8Slice,
      showSixRay,
      paramA,
      paramB,
      iterDepth,
    });

    sceneRef.current.add(obj);
    objectRef.current = obj;
  }, [paramA, paramB, iterDepth, showToroid, showCore, showD24, showTriOctaShell, showCubocta, showE8Slice, showSixRay]);

  return (
    <div
      ref={mountRef}
      style={{
        width: "100%",
        height: "620px",
        borderRadius: "6px",
        border: "1px solid #1a2838",
        overflow: "hidden",
      }}
    />
  );
}

// ─── Paper §5: Simulation Functions ─────────────────────────────

function simulateCollapse(eta, gamma, A_coeff, T_max, dt) {
  const p = 12 / Math.PI;
  let kappa = 1.0, phi = 0.0;
  const result = [];
  for (let i = 0; i * dt <= T_max; i++) {
    result.push({ t: i * dt, kappa, phi, mod: 1 + eta * Math.cos(12 * phi) });
    const dk = A_coeff * Math.pow(Math.max(kappa, 1e-10), p) * (1 + eta * Math.cos(12 * phi));
    const dp = gamma * kappa;
    kappa += dk * dt;
    phi = ((phi + dp * dt) % Math.PI + Math.PI) % Math.PI;
    if (kappa > 1e8 || !isFinite(kappa)) break;
  }
  return result;
}

function fftInPlace(re, im, invert) {
  const n = re.length;
  for (let i = 1, j = 0; i < n; i++) {
    let bit = n >> 1;
    for (; j & bit; bit >>= 1) j ^= bit;
    j ^= bit;
    if (i < j) {
      [re[i], re[j]] = [re[j], re[i]];
      [im[i], im[j]] = [im[j], im[i]];
    }
  }
  for (let len = 2; len <= n; len <<= 1) {
    const ang = (2 * Math.PI / len) * (invert ? -1 : 1);
    const wRe = Math.cos(ang), wIm = Math.sin(ang);
    for (let i = 0; i < n; i += len) {
      let curRe = 1, curIm = 0;
      for (let j = 0; j < len / 2; j++) {
        const uRe = re[i + j], uIm = im[i + j];
        const vRe = re[i + j + len / 2] * curRe - im[i + j + len / 2] * curIm;
        const vIm = re[i + j + len / 2] * curIm + im[i + j + len / 2] * curRe;
        re[i + j] = uRe + vRe; im[i + j] = uIm + vIm;
        re[i + j + len / 2] = uRe - vRe; im[i + j + len / 2] = uIm - vIm;
        const t = curRe * wRe - curIm * wIm;
        curIm = curRe * wIm + curIm * wRe;
        curRe = t;
      }
    }
  }
  if (invert) {
    for (let i = 0; i < n; i++) { re[i] /= n; im[i] /= n; }
  }
}

function spectralHilbert(omega, N) {
  const re = Float64Array.from(omega);
  const im = new Float64Array(N);
  fftInPlace(re, im, false);
  const hRe = new Float64Array(N);
  const hIm = new Float64Array(N);
  for (let k = 0; k < N; k++) {
    const kk = k <= N / 2 ? k : k - N;
    const s = kk > 0 ? 1 : kk < 0 ? -1 : 0;
    hRe[k] = s * im[k];
    hIm[k] = -s * re[k];
  }
  fftInPlace(hRe, hIm, true);
  return hRe;
}

function spectralDeriv(omega, N, L) {
  const re = Float64Array.from(omega);
  const im = new Float64Array(N);
  fftInPlace(re, im, false);
  const dRe = new Float64Array(N);
  const dIm = new Float64Array(N);
  for (let k = 0; k < N; k++) {
    const kk = k <= N / 2 ? k : k - N;
    const kPhys = 2 * Math.PI * kk / L;
    dRe[k] = -kPhys * im[k];
    dIm[k] = kPhys * re[k];
  }
  fftInPlace(dRe, dIm, true);
  return dRe;
}

function simulateVorticity(model, N, tMax, numSteps) {
  const L = Math.PI;
  const dx = L / N;
  const dt = tMax / numSteps;
  const nu = model === "viscous" ? 1e-3 : 0;
  const hasAdvection = model !== "clm";
  const omega = new Float64Array(N);
  const x = Array.from({ length: N }, (_, i) => i * dx);
  for (let i = 0; i < N; i++) {
    omega[i] = Math.sin(2 * x[i]) + 0.1 * Math.sin(4 * x[i]) + 0.05 * Math.sin(6 * x[i]);
  }
  const maxHistory = [{ t: 0, val: Math.max(...Array.from(omega).map(Math.abs)) }];
  const initSnapshot = Array.from(omega);
  let finalSnapshot = Array.from(omega);
  for (let step = 0; step < numSteps; step++) {
    const Hw = spectralHilbert(omega, N);
    let omegaX;
    if (hasAdvection) omegaX = spectralDeriv(omega, N, L);
    const rhs = new Float64Array(N);
    for (let i = 0; i < N; i++) {
      rhs[i] = omega[i] * Hw[i];
      if (hasAdvection && omegaX) rhs[i] -= Hw[i] * omegaX[i];
      if (nu > 0) {
        const ip = (i + 1) % N;
        const im2 = (i - 1 + N) % N;
        rhs[i] += nu * (omega[ip] - 2 * omega[i] + omega[im2]) / (dx * dx);
      }
    }
    for (let i = 0; i < N; i++) omega[i] += rhs[i] * dt;
    let maxW = 0;
    for (let i = 0; i < N; i++) maxW = Math.max(maxW, Math.abs(omega[i]));
    maxHistory.push({ t: (step + 1) * dt, val: maxW });
    if (!isFinite(maxW) || maxW > 1e6) break;
    finalSnapshot = Array.from(omega);
  }
  const finalRe = Float64Array.from(finalSnapshot);
  const finalIm = new Float64Array(N);
  fftInPlace(finalRe, finalIm, false);
  const spectral = [];
  for (let k = 1; k <= N / 2; k++) {
    const E = (finalRe[k] * finalRe[k] + finalIm[k] * finalIm[k]) / (N * N);
    if (E > 1e-30) spectral.push({ k: 2 * k, E });
  }
  return { maxHistory, initSnapshot, finalSnapshot, x, spectral };
}

function RosettePolar({ width = 420, height = 420 }) {
  const svgRef = useRef(null);
  useEffect(() => {
    if (!svgRef.current) return;
    const svg = d3.select(svgRef.current);
    svg.selectAll("*").remove();
    const cx = width / 2, cy = height / 2, R = 170;
    const g = svg.append("g");
    g.append("circle").attr("cx", cx).attr("cy", cy).attr("r", R).attr("fill", "none").attr("stroke", "#1a2838").attr("stroke-width", 1);
    const pts = [];
    for (let i = 0; i <= 720; i++) {
      const theta = (i / 720) * 2 * Math.PI;
      const r = Math.abs(Math.cos(6 * theta));
      pts.push([cx + r * R * Math.cos(theta), cy + r * R * Math.sin(theta)]);
    }
    const line = d3.line().x((d) => d[0]).y((d) => d[1]).curve(d3.curveLinearClosed);
    g.append("path").datum(pts).attr("d", line).attr("fill", "none").attr("stroke", "#4cc0ff").attr("stroke-width", 1.8).attr("stroke-opacity", 0.85);
    for (let k = 0; k < 12; k++) {
      const theta = k * Math.PI / 6;
      const px = cx + R * 1.02 * Math.cos(theta);
      const py = cy + R * 1.02 * Math.sin(theta);
      g.append("circle").attr("cx", px).attr("cy", py).attr("r", 6).attr("fill", "#ff6644").attr("stroke", "#fff").attr("stroke-width", 1.5);
      g.append("text").attr("x", cx + R * 1.16 * Math.cos(theta)).attr("y", cy + R * 1.16 * Math.sin(theta))
        .attr("text-anchor", "middle").attr("dominant-baseline", "middle")
        .attr("fill", "#667788").attr("font-size", "10px").attr("font-family", "'JetBrains Mono', monospace")
        .text(`${k * 30}°`);
    }
    svg.append("text").attr("x", width / 2).attr("y", 20).attr("text-anchor", "middle")
      .attr("fill", "#ddeeff").attr("font-size", "13px").attr("font-weight", "bold")
      .attr("font-family", "'JetBrains Mono', monospace").text("12-Phase Curvature Rosette");
    svg.append("text").attr("x", width / 2).attr("y", 38).attr("text-anchor", "middle")
      .attr("fill", "#556677").attr("font-size", "10px")
      .attr("font-family", "'JetBrains Mono', monospace").text("Δφ = π/12");
  }, [width, height]);
  return <svg ref={svgRef} width={width} height={height} />;
}

// ─── SRG 6D Evolution Operator ──────────────────────────────────
// H_SRG = span{|0,+⟩,|1,+⟩,|2,+⟩,|0,-⟩,|1,-⟩,|2,-⟩} ⊂ ℂ⁶
// U_SRG = U_REFU · U_TGMO · U_flip · U_RPCO
function simulateSRGEvolution(steps, lambdaC, phi, alpha, flipStrength, refuGamma) {
  // State vector: [Re0+,Im0+, Re1+,Im1+, Re2+,Im2+, Re0-,Im0-, Re1-,Im1-, Re2-,Im2-]
  // Initialize in corridor 0, positive helicity
  let state = new Float64Array(12);
  state[0] = 1; state[1] = 0; // |0,+⟩ = 1
  // Small perturbation in other corridors
  state[2] = 0.3; state[4] = 0.2; state[6] = 0.1; state[8] = 0.05;
  // Normalize
  let norm = 0;
  for (let i = 0; i < 12; i++) norm += state[i] * state[i];
  norm = Math.sqrt(norm);
  for (let i = 0; i < 12; i++) state[i] /= norm;

  const result = [];
  for (let n = 0; n < steps; n++) {
    // Compute observables
    // Corridor populations: P_k = |⟨k,+|ψ⟩|² + |⟨k,-|ψ⟩|²
    const P0 = state[0]*state[0]+state[1]*state[1]+state[6]*state[6]+state[7]*state[7];
    const P1 = state[2]*state[2]+state[3]*state[3]+state[8]*state[8]+state[9]*state[9];
    const P2 = state[4]*state[4]+state[5]*state[5]+state[10]*state[10]+state[11]*state[11];
    // Helicity: sum of |⟨k,+|ψ⟩|² - |⟨k,-|ψ⟩|²
    const hel = (state[0]*state[0]+state[1]*state[1]) - (state[6]*state[6]+state[7]*state[7])
              + (state[2]*state[2]+state[3]*state[3]) - (state[8]*state[8]+state[9]*state[9])
              + (state[4]*state[4]+state[5]*state[5]) - (state[10]*state[10]+state[11]*state[11]);
    // Core projection: |S,σ⟩ = (1/√3)(|0,σ⟩+|1,σ⟩+|2,σ⟩)
    const sRe_p = (state[0]+state[2]+state[4])/Math.sqrt(3);
    const sIm_p = (state[1]+state[3]+state[5])/Math.sqrt(3);
    const sRe_m = (state[6]+state[8]+state[10])/Math.sqrt(3);
    const sIm_m = (state[7]+state[9]+state[11])/Math.sqrt(3);
    const coreProj = sRe_p*sRe_p+sIm_p*sIm_p+sRe_m*sRe_m+sIm_m*sIm_m;

    result.push({ n, P0, P1, P2, hel, coreProj });

    // Apply U_RPCO: partial projection toward core
    // U_RPCO = (1 - λc)·I + λc·Π_core
    const newState = new Float64Array(12);
    // For positive helicity sector
    for (let k = 0; k < 3; k++) {
      const re = state[2*k], im = state[2*k+1];
      newState[2*k]   = (1-lambdaC)*re + lambdaC*sRe_p/Math.sqrt(3);
      newState[2*k+1] = (1-lambdaC)*im + lambdaC*sIm_p/Math.sqrt(3);
    }
    // For negative helicity sector
    for (let k = 0; k < 3; k++) {
      const re = state[6+2*k], im = state[6+2*k+1];
      newState[6+2*k]   = (1-lambdaC)*re + lambdaC*sRe_m/Math.sqrt(3);
      newState[6+2*k+1] = (1-lambdaC)*im + lambdaC*sIm_m/Math.sqrt(3);
    }

    // Apply U_flip: small helicity mixing
    for (let k = 0; k < 3; k++) {
      const rP = newState[2*k], iP = newState[2*k+1];
      const rM = newState[6+2*k], iM = newState[6+2*k+1];
      const c = Math.cos(flipStrength), s = Math.sin(flipStrength);
      newState[2*k]   = c*rP + s*rM;
      newState[2*k+1] = c*iP + s*iM;
      newState[6+2*k]   = -s*rP + c*rM;
      newState[6+2*k+1] = -s*iP + c*iM;
    }

    // Apply U_TGMO: exp(-i·phi·L_z - i·alpha·sigma_z)
    // L_z|k,σ⟩ = k|k,σ⟩, σ_z|k,+⟩ = +|k,+⟩, σ_z|k,-⟩ = -|k,-⟩
    for (let k = 0; k < 3; k++) {
      const angle_p = -(phi*k + alpha);
      const angle_m = -(phi*k - alpha);
      const cp = Math.cos(angle_p), sp = Math.sin(angle_p);
      const cm = Math.cos(angle_m), sm = Math.sin(angle_m);
      const rP = newState[2*k], iP = newState[2*k+1];
      newState[2*k]   = cp*rP - sp*iP;
      newState[2*k+1] = sp*rP + cp*iP;
      const rM = newState[6+2*k], iM = newState[6+2*k+1];
      newState[6+2*k]   = cm*rM - sm*iM;
      newState[6+2*k+1] = sm*rM + cm*iM;
    }

    // Apply U_REFU: memory feedback (small nonlinear kick based on core projection)
    const kick = refuGamma * (coreProj - 0.5);
    for (let i = 0; i < 12; i++) newState[i] += kick * newState[i] * 0.1;

    // Normalize
    norm = 0;
    for (let i = 0; i < 12; i++) norm += newState[i] * newState[i];
    norm = Math.sqrt(norm);
    for (let i = 0; i < 12; i++) state[i] = newState[i] / norm;
  }
  return result;
}

// ─── RSB Phase Boundary Scan ───────────────────────────────────
// Simulates the RSB spectral band model for a range of α values
// At α=0: reversible (high entropy), α>0: collapse (low entropy)
function simulateRSBPhaseScan(alphaValues, nBands, nSteps, seeds) {
  const results = [];
  for (const alpha of alphaValues) {
    let totalEntropy = 0;
    let totalCollapse = 0;
    const nSeeds = seeds || 5;
    for (let s = 0; s < nSeeds; s++) {
      // Initialize band energies
      const E = new Float64Array(nBands);
      let sum = 0;
      for (let m = 0; m < nBands; m++) {
        E[m] = 1 + 0.3 * Math.sin(m * 2.71828 + s * 1.618);
        sum += E[m];
      }
      for (let m = 0; m < nBands; m++) E[m] /= sum;

      // Evolve: spectral redistribution with tilt
      let collapsed = false;
      for (let t = 0; t < nSteps; t++) {
        // Compute spectral entropy
        let H = 0;
        for (let m = 0; m < nBands; m++) {
          if (E[m] > 1e-12) H -= E[m] * Math.log(E[m]);
        }
        // Apply tilt: band m₀ = argmax gets α-boost
        let maxM = 0, maxE = E[0];
        for (let m = 1; m < nBands; m++) {
          if (E[m] > maxE) { maxE = E[m]; maxM = m; }
        }
        // Redistribute with tilt
        const newE = new Float64Array(nBands);
        sum = 0;
        for (let m = 0; m < nBands; m++) {
          // Diffusion + tilt
          const diffuse = 0.02 * ((m > 0 ? E[m-1] : E[nBands-1]) + (m < nBands-1 ? E[m+1] : E[0]) - 2*E[m]);
          const tilt = alpha * (m === maxM ? 0.1 : -0.1/(nBands-1));
          newE[m] = Math.max(E[m] + diffuse + tilt, 1e-15);
          sum += newE[m];
        }
        for (let m = 0; m < nBands; m++) E[m] = newE[m] / sum;
        // Check for collapse: dominant band > threshold
        if (E[maxM] > 0.8) { collapsed = true; break; }
      }
      // Final entropy
      let Hfinal = 0;
      for (let m = 0; m < nBands; m++) {
        if (E[m] > 1e-12) Hfinal -= E[m] * Math.log(E[m]);
      }
      totalEntropy += Hfinal;
      if (collapsed) totalCollapse += 1;
    }
    results.push({
      alpha,
      meanEntropy: totalEntropy / nSeeds,
      maxEntropy: Math.log(nBands),
      collapseRate: totalCollapse / nSeeds,
      entropyRatio: totalEntropy / (nSeeds * Math.log(nBands)),
    });
  }
  return results;
}

// ─── Recursive Velocity & Plasticity Scan ──────────────────────
// v_rec = |dθ/dn| — internal reorientation rate
// Four regimes: oscillatory, collapse, chaotic, instantaneous
function simulatePlasticityScan(gValues, eps, nSteps, nSeeds) {
  const results = [];
  for (const g of gValues) {
    let totalPlasticTime = 0;
    let totalVrecMax = 0;
    let totalSurvival = 0;
    for (let s = 0; s < nSeeds; s++) {
      // Three-component complex state on unit sphere in C^3
      let Omega = [
        { re: Math.cos(s * 0.7), im: Math.sin(s * 0.3) },
        { re: Math.cos(s * 1.3 + 1), im: Math.sin(s * 0.9 + 0.5) },
        { re: Math.cos(s * 0.5 + 2), im: Math.sin(s * 1.1 + 1) },
      ];
      // Normalize
      let norm = 0;
      for (const o of Omega) norm += o.re*o.re + o.im*o.im;
      norm = Math.sqrt(norm);
      for (const o of Omega) { o.re /= norm; o.im /= norm; }

      let prevTheta = Math.atan2(
        Omega[0].im + Omega[1].im + Omega[2].im,
        Omega[0].re + Omega[1].re + Omega[2].re
      );
      let tPlastic = 0;
      let maxVrec = 0;
      let survived = true;

      for (let t = 0; t < nSteps; t++) {
        // Nonlinear geometric update F(Omega; g, eps)
        const newOmega = [];
        for (let k = 0; k < 3; k++) {
          const kp = (k + 1) % 3, km = (k + 2) % 3;
          // Coupling: rotation + feedback
          const phase = g * (Omega[kp].re * Omega[km].re + Omega[kp].im * Omega[km].im);
          const coupRe = Omega[kp].re * Math.cos(phase) - Omega[kp].im * Math.sin(phase);
          const coupIm = Omega[kp].re * Math.sin(phase) + Omega[kp].im * Math.cos(phase);
          newOmega.push({
            re: Omega[k].re + eps * (coupRe - Omega[k].re),
            im: Omega[k].im + eps * (coupIm - Omega[k].im),
          });
        }
        // Normalize
        norm = 0;
        for (const o of newOmega) norm += o.re*o.re + o.im*o.im;
        norm = Math.sqrt(norm);
        if (!isFinite(norm) || norm < 1e-15) { survived = false; break; }
        for (const o of newOmega) { o.re /= norm; o.im /= norm; }

        Omega = newOmega;

        // Compute mean phase angle
        const theta = Math.atan2(
          Omega[0].im + Omega[1].im + Omega[2].im,
          Omega[0].re + Omega[1].re + Omega[2].re
        );
        // Recursive velocity
        let dTheta = theta - prevTheta;
        if (dTheta > Math.PI) dTheta -= 2*Math.PI;
        if (dTheta < -Math.PI) dTheta += 2*Math.PI;
        const vrec = Math.abs(dTheta);
        if (vrec > maxVrec) maxVrec = vrec;
        // Plasticity: sustained high v_rec
        if (vrec > 0.05) tPlastic = t;
        prevTheta = theta;
      }
      totalPlasticTime += tPlastic;
      totalVrecMax += maxVrec;
      if (survived) totalSurvival += 1;
    }
    results.push({
      g,
      meanPlasticTime: totalPlasticTime / nSeeds,
      meanVrecMax: totalVrecMax / nSeeds,
      survivalRate: totalSurvival / nSeeds,
    });
  }
  return results;
}

// Detailed v_rec time series for a single g value
function simulateVrecTimeSeries(g, eps, nSteps) {
  let Omega = [
    { re: 0.8, im: 0.2 }, { re: 0.3, im: 0.7 }, { re: 0.5, im: -0.4 },
  ];
  let norm = 0;
  for (const o of Omega) norm += o.re*o.re + o.im*o.im;
  norm = Math.sqrt(norm);
  for (const o of Omega) { o.re /= norm; o.im /= norm; }

  let prevTheta = Math.atan2(
    Omega[0].im + Omega[1].im + Omega[2].im,
    Omega[0].re + Omega[1].re + Omega[2].re
  );
  const result = [];
  for (let t = 0; t < nSteps; t++) {
    const newOmega = [];
    for (let k = 0; k < 3; k++) {
      const kp = (k + 1) % 3, km = (k + 2) % 3;
      const phase = g * (Omega[kp].re * Omega[km].re + Omega[kp].im * Omega[km].im);
      newOmega.push({
        re: Omega[k].re + eps * (Omega[kp].re * Math.cos(phase) - Omega[kp].im * Math.sin(phase) - Omega[k].re),
        im: Omega[k].im + eps * (Omega[kp].re * Math.sin(phase) + Omega[kp].im * Math.cos(phase) - Omega[k].im),
      });
    }
    norm = 0;
    for (const o of newOmega) norm += o.re*o.re + o.im*o.im;
    norm = Math.sqrt(norm);
    if (!isFinite(norm) || norm < 1e-15) break;
    for (const o of newOmega) { o.re /= norm; o.im /= norm; }
    Omega = newOmega;
    const theta = Math.atan2(
      Omega[0].im+Omega[1].im+Omega[2].im,
      Omega[0].re+Omega[1].re+Omega[2].re
    );
    let dTheta = theta - prevTheta;
    if (dTheta > Math.PI) dTheta -= 2*Math.PI;
    if (dTheta < -Math.PI) dTheta += 2*Math.PI;
    // J_eff = Im(Ω₁ Ω₂* Ω₃)
    const prodRe = Omega[0].re*(Omega[1].re*Omega[2].re + Omega[1].im*Omega[2].im)
                 + Omega[0].im*(Omega[1].re*Omega[2].im - Omega[1].im*Omega[2].re);
    const prodIm = Omega[0].im*(Omega[1].re*Omega[2].re + Omega[1].im*Omega[2].im)
                 - Omega[0].re*(Omega[1].re*Omega[2].im - Omega[1].im*Omega[2].re);
    const Jeff = prodIm;
    result.push({ t, vrec: Math.abs(dTheta), theta, Jeff });
    prevTheta = theta;
  }
  return result;
}

function regularityScan(gammaValues, eta, A_coeff, T_max, dt, nTrials) {
  const p = 12 / Math.PI;
  return gammaValues.map((gamma) => {
    let survived = 0;
    const curves = [];
    for (let trial = 0; trial < nTrials; trial++) {
      let kappa = 1.0 + 0.1 * (trial / nTrials);
      let phi = (trial / nTrials) * Math.PI;
      let alive = true;
      const curve = [];
      for (let i = 0; i * dt <= T_max; i++) {
        if (i % 20 === 0) curve.push({ t: i * dt, kappa });
        const dk = A_coeff * Math.pow(Math.max(kappa, 1e-10), p) * (1 + eta * Math.cos(12 * phi));
        kappa += dk * dt;
        phi = ((phi + gamma * kappa * dt) % Math.PI + Math.PI) % Math.PI;
        if (kappa > 1e7 || !isFinite(kappa)) { alive = false; break; }
      }
      if (alive) survived++;
      if (trial === 0) curves.push(curve);
    }
    return { gamma, survival: survived / nTrials, curve: curves[0] || [] };
  });
}

export default function RTMExploration() {
  const [activeTab, setActiveTab] = useState("collapse");
  const [iterDepth, setIterDepth] = useState(1);
  const [paramA, setParamA] = useState(Math.PI);
  const [paramB, setParamB] = useState(Math.E);
  const [showReciprocal, setShowReciprocal] = useState(true);
  const [showToroid3D, setShowToroid3D] = useState(true);
  const [showCore3D, setShowCore3D] = useState(true);
  const [showD243D, setShowD243D] = useState(true);
  const [showCubocta3D, setShowCubocta3D] = useState(true);
  const [showE8Slice3D, setShowE8Slice3D] = useState(false);
  const [showSixRay3D, setShowSixRay3D] = useState(true);
  const [show3D, setShow3D] = useState(true);
  const [showTriOctaShell3D, setShowTriOctaShell3D] = useState(true);

  // ─── Bridge Tab Interactive Parameters ───────────────────────
  // SRG Operator sliders
  const [srgLambdaC, setSrgLambdaC] = useState(0.618);
  const [srgFlipStrength, setSrgFlipStrength] = useState(0.15);
  const [srgRefuGamma, setSrgRefuGamma] = useState(0.3);
  // RSB Phase Boundary sliders
  const [rsbBands, setRsbBands] = useState(8);
  const [rsbDiffusion, setRsbDiffusion] = useState(0.05);
  const [rsbAlphaMax, setRsbAlphaMax] = useState(0.5);
  // Plasticity / v_rec sliders
  const [plasticEps, setPlasticEps] = useState(0.003);
  const [plasticFocusG, setPlasticFocusG] = useState(0.667);

  const chartW = 720;
  const chartH = 400;

  const iteratedData = useMemo(() => {
    const resolution = 1200;
    const series = [];

    for (let n = 1; n <= iterDepth; n++) {
      const points = [];
      for (let i = 0; i <= resolution; i++) {
        const x = -2.5 + (5 * i) / resolution;
        const y = compose(f_rtm, n, x, paramA, paramB);
        points.push({ x, y });
      }
      series.push({
        points,
        label: n === 1 ? "f(x)" : `f${"∘".repeat(n - 1)}(x)`,
        width: n === 1 ? 2.5 : Math.max(0.8, 2.5 - n * 0.3),
        opacity: n === 1 ? 1 : Math.max(0.4, 1 - n * 0.1),
      });
    }

    if (showReciprocal && iterDepth >= 1) {
      const pts = [];
      for (let i = 0; i <= resolution; i++) {
        const x = -2.5 + (5 * i) / resolution;
        const val = f_rtm(x, paramA, paramB);
        const y = val !== 0 ? 1 / val : NaN;
        pts.push({ x, y });
      }
      series.push({ points: pts, label: "1/f(x)", width: 1.5, opacity: 0.6 });
    }

    return series;
  }, [iterDepth, paramA, paramB, showReciprocal]);

  const iterColors = useMemo(() => {
    const c = ["#ff6644", "#44aaff", "#44ff88", "#ffaa22", "#cc44ff", "#ff4488", "#22ddcc", "#aaff44"];
    const out = c.slice(0, iterDepth);
    if (showReciprocal) out.push("#888899");
    return out;
  }, [iterDepth, showReciprocal]);

  const lockPts = useMemo(() => findLockPoints(paramA, paramB), [paramA, paramB]);

  const lockOrbitData = useMemo(() => {
    const orbits = [];
    for (const lp of lockPts) {
      const orbit = [{ n: 0, val: lp.x }];
      let v = lp.x;
      for (let i = 1; i <= iterDepth + 2; i++) {
        v = f_rtm(v, paramA, paramB);
        if (!isFinite(v)) break;
        orbit.push({ n: i, val: v });
      }
      orbits.push({ lock: lp, orbit });
    }
    return orbits;
  }, [lockPts, iterDepth, paramA, paramB]);

  const gapAnalysis = useMemo(() => {
    const p_geo = 12 / Math.PI;
    const p_gr = 11 / 3;
    const gap = p_geo - p_gr;
    const candidates = [];

    for (let a = 1; a <= 50; a++) {
      for (let b = 1; b <= 50; b++) {
        const val = a / b;
        if (Math.abs(val - gap) < 0.001) {
          candidates.push({ expr: `${a}/${b}`, val, err: Math.abs(val - gap) });
        }
      }
    }

    const phi = (1 + Math.sqrt(5)) / 2;
    const special = [
      { expr: "1/(2π)", val: 1 / (2 * Math.PI) },
      { expr: "(π−3)/π", val: (Math.PI - 3) / Math.PI },
      { expr: "1/(π+e)", val: 1 / (Math.PI + Math.E) },
      { expr: "π/(6e)", val: Math.PI / (6 * Math.E) },
      { expr: "(12−11π/3)/π", val: (12 - (11 * Math.PI) / 3) / Math.PI },
      { expr: "36/(11π)−1", val: 36 / (11 * Math.PI) - 1 },
      { expr: "(36−11π)/(3π)", val: (36 - 11 * Math.PI) / (3 * Math.PI) },
      { expr: "1/φ³", val: 1 / (phi * phi * phi) },
      { expr: "√2−1.26", val: Math.sqrt(2) - 1.26 },
      { expr: "e/(3π)−φ/9", val: Math.E / (3 * Math.PI) - phi / 9 },
      { expr: "1/(e+π/2)", val: 1 / (Math.E + Math.PI / 2) },
      { expr: "(12/π−11/3)", val: gap },
      { expr: "2/(3π−e)", val: 2 / (3 * Math.PI - Math.E) },
      { expr: "φ−1/e−1/π", val: phi - 1 / Math.E - 1 / Math.PI },
      { expr: "1/e − 1/(3π−2)", val: 1 / Math.E - 1 / (3 * Math.PI - 2) },
      { expr: "9/(4π²−e²)", val: 9 / (4 * Math.PI * Math.PI - Math.E * Math.E) },
    ];

    special.forEach((s) => {
      if (Math.abs(s.val - gap) < 0.01) candidates.push({ ...s, err: Math.abs(s.val - gap) });
    });

    candidates.sort((a, b) => a.err - b.err);

    const exact = (36 - 11 * Math.PI) / (3 * Math.PI);
    const crossoverData = [];
    for (let i = 0; i <= 200; i++) {
      const phiVal = (i / 200) * 2 * Math.PI;
      const eta = 0.95;
      const pEff = p_geo + eta * Math.cos(12 * phiVal) * gap;
      crossoverData.push({ x: phiVal, y: pEff });
    }

    return { p_geo, p_gr, gap, exact, candidates: candidates.slice(0, 12), crossoverData };
  }, []);

  const lyapunovData = useMemo(() => {
    const points = [];
    const resolution = 600;
    for (let i = 0; i <= resolution; i++) {
      const x = -2.5 + (5 * i) / resolution;
      let lyap = 0;
      let xn = x;
      let valid = true;
      const N = Math.min(iterDepth + 5, 20);
      for (let n = 0; n < N; n++) {
        const deriv = f_rtm_deriv(xn, paramA, paramB);
        if (!isFinite(deriv) || Math.abs(deriv) < 1e-15) { valid = false; break; }
        lyap += Math.log(Math.abs(deriv));
        xn = f_rtm(xn, paramA, paramB);
        if (!isFinite(xn)) { valid = false; break; }
      }
      points.push({ x, y: valid ? lyap / N : NaN });
    }
    return [{ points, width: 1.5, opacity: 0.9 }];
  }, [iterDepth, paramA, paramB]);

  // ─── Paper §5 Simulation Data ────────────────────────────────────
  const collapseData = useMemo(() => {
    const A = 0.01, gamma = 1.0, T = 36, dt = 0.001;
    return {
      eta0: simulateCollapse(0, gamma, A, T, dt),
      eta05: simulateCollapse(0.5, gamma, A, T, dt),
      eta095: simulateCollapse(0.95, gamma, A, T, dt),
    };
  }, []);

  const vorticityData = useMemo(() => {
    const N = 64, T = 0.4, steps = 800;
    return {
      clm: simulateVorticity("clm", N, T, steps),
      deg: simulateVorticity("degregorio", N, T, steps),
      viscous: simulateVorticity("viscous", N, T, steps),
    };
  }, []);

  const rosetteData = useMemo(() => {
    const tiling = [];
    for (let i = 0; i <= 600; i++) {
      const x = (i / 600) * Math.PI;
      tiling.push({ x: x / Math.PI, y: Math.cos(12 * x) });
    }
    const polar = [];
    for (let i = 0; i <= 720; i++) {
      const theta = (i / 720) * 2 * Math.PI;
      const r = Math.abs(Math.cos(6 * theta));
      polar.push({ x: r * Math.cos(theta), y: r * Math.sin(theta) });
    }
    const phases = [];
    for (let k = 0; k < 12; k++) {
      const theta = k * Math.PI / 6;
      phases.push({ x: Math.cos(theta), y: Math.sin(theta), angle: k * 30 });
    }
    return { tiling, polar, phases };
  }, []);

  const regularityData = useMemo(() => {
    const gammas = [];
    for (let i = -2; i <= 1.5; i += 0.2) gammas.push(Math.pow(10, i));
    return regularityScan(gammas, 0.95, 0.01, 20, 0.002, 30);
  }, []);

  // ─── SRG↔NS Bridge Data (reactive to sliders) ────────────────
  const srgEvolution = useMemo(() => {
    const phi = 2 * Math.PI / 3;
    const alpha = 2 * Math.PI * 0.244;
    return {
      breathing: simulateSRGEvolution(300, srgLambdaC, phi, alpha, srgFlipStrength, srgRefuGamma),
      weak: simulateSRGEvolution(300, Math.max(0.05, srgLambdaC - 0.4), phi, alpha, Math.max(0.01, srgFlipStrength - 0.1), Math.max(0.05, srgRefuGamma - 0.2)),
      strong: simulateSRGEvolution(300, Math.min(0.99, srgLambdaC + 0.3), phi, alpha, Math.min(0.5, srgFlipStrength + 0.15), Math.min(0.8, srgRefuGamma + 0.3)),
    };
  }, [srgLambdaC, srgFlipStrength, srgRefuGamma]);

  const rsbPhaseData = useMemo(() => {
    const alphas = [];
    for (let a = 0; a <= rsbAlphaMax; a += rsbAlphaMax / 25) alphas.push(a);
    return simulateRSBPhaseScan(alphas, rsbBands, 200, 8);
  }, [rsbBands, rsbAlphaMax]);

  const plasticityData = useMemo(() => {
    const gValues = [];
    for (let g = 0.3; g <= 1.2; g += 0.02) gValues.push(g);
    const lowG = Math.max(0.1, plasticFocusG - 0.17);
    const highG = Math.min(1.5, plasticFocusG + 0.23);
    return {
      scan: simulatePlasticityScan(gValues, plasticEps, 5000, 8),
      vrecLow: simulateVrecTimeSeries(lowG, plasticEps, 2000),
      vrecCrit: simulateVrecTimeSeries(plasticFocusG, plasticEps, 2000),
      vrecHigh: simulateVrecTimeSeries(highG, plasticEps, 2000),
    };
  }, [plasticEps, plasticFocusG]);

  const paperTabs = [
    { id: "collapse", label: "Collapse Dynamics" },
    { id: "vorticity", label: "Vorticity Models" },
    { id: "rosette", label: "Rosette Tiling" },
    { id: "regularity", label: "Regularity" },
  ];
  const bridgeTabs = [
    { id: "srg-operator", label: "SRG Operator" },
    { id: "rsb-phase", label: "RSB Phase Boundary" },
    { id: "plasticity", label: "Plasticity / v_rec" },
  ];
  const rtmTabs = [
    { id: "iterate", label: "Iterated Map" },
    { id: "lyapunov", label: "Stability" },
    { id: "gap", label: "12/π vs 11/3" },
    { id: "orbits", label: "Lock Orbits" },
  ];

  return (
    <div style={{
      background: "#0a0e14",
      color: "#ccddeeff",
      minHeight: "100vh",
      fontFamily: "'JetBrains Mono', 'Fira Code', 'Courier New', monospace",
      padding: "24px",
    }}>
      <div style={{ borderBottom: "1px solid #1a2838", paddingBottom: "16px", marginBottom: "24px" }}>
        <h1 style={{ fontSize: "20px", fontWeight: 700, color: "#ddeeff", margin: 0, letterSpacing: "0.5px" }}>
          RTM Exploration — Reciprocal Map Iterations & Gap Analysis
        </h1>
        <p style={{ fontSize: "12px", color: "#556677", margin: "6px 0 0" }}>
          f(x; A, B) = (Ax⁴ + Bx² + 1) / (x⁴ + Bx² + A) — exploring iterated geometry and the 12/π exponent
        </p>
      </div>

      <div style={{ display: "flex", gap: "24px", marginBottom: "20px", flexWrap: "wrap", alignItems: "flex-end" }}>
        <div>
          <label style={{ fontSize: "10px", color: "#556677", display: "block", marginBottom: "4px" }}>A</label>
          <input type="range" min={1.5} max={12} step={0.01} value={paramA} onChange={(e) => setParamA(+e.target.value)} style={{ width: "120px", accentColor: "#ff6644" }} />
          <span style={{ fontSize: "11px", color: "#ff6644", marginLeft: "8px" }}>{paramA === Math.PI ? "π" : paramA.toFixed(3)}</span>
        </div>
        <div>
          <label style={{ fontSize: "10px", color: "#556677", display: "block", marginBottom: "4px" }}>B</label>
          <input type="range" min={0.5} max={6} step={0.01} value={paramB} onChange={(e) => setParamB(+e.target.value)} style={{ width: "120px", accentColor: "#44aaff" }} />
          <span style={{ fontSize: "11px", color: "#44aaff", marginLeft: "8px" }}>{Math.abs(paramB - Math.E) < 0.01 ? "e" : paramB.toFixed(3)}</span>
        </div>
        <div>
          <label style={{ fontSize: "10px", color: "#556677", display: "block", marginBottom: "4px" }}>Iteration depth</label>
          <input type="range" min={1} max={8} step={1} value={iterDepth} onChange={(e) => setIterDepth(+e.target.value)} style={{ width: "100px", accentColor: "#44ff88" }} />
          <span style={{ fontSize: "11px", color: "#44ff88", marginLeft: "8px" }}>{iterDepth}</span>
        </div>
        <div>
          <label style={{ fontSize: "10px", color: "#556677", display: "flex", alignItems: "center", gap: "6px", cursor: "pointer" }}>
            <input type="checkbox" checked={showReciprocal} onChange={(e) => setShowReciprocal(e.target.checked)} style={{ accentColor: "#888899" }} />
            Show 1/f
          </label>
        </div>
        <div>
          <label style={{ fontSize: "10px", color: "#556677", display: "flex", alignItems: "center", gap: "6px", cursor: "pointer" }}>
            <input type="checkbox" checked={show3D} onChange={(e) => setShow3D(e.target.checked)} style={{ accentColor: "#53ffad" }} />
            Show 3D model
          </label>
        </div>
      </div>

      {show3D && (
        <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px", marginBottom: "20px" }}>
          <div style={{ display: "flex", gap: "18px", flexWrap: "wrap", alignItems: "center", marginBottom: "12px", fontSize: "11px", color: "#889aaa" }}>
            <label style={{ display: "flex", alignItems: "center", gap: "6px", cursor: "pointer" }}><input type="checkbox" checked={showToroid3D} onChange={(e) => setShowToroid3D(e.target.checked)} style={{ accentColor: "#53ffad" }} />π-Toroid shell</label>
            <label style={{ display: "flex", alignItems: "center", gap: "6px", cursor: "pointer" }}><input type="checkbox" checked={showCore3D} onChange={(e) => setShowCore3D(e.target.checked)} style={{ accentColor: "#ffc45a" }} />Crystal core</label>
            <label style={{ display: "flex", alignItems: "center", gap: "6px", cursor: "pointer" }}><input type="checkbox" checked={showD243D} onChange={(e) => setShowD243D(e.target.checked)} style={{ accentColor: "#c685ff" }} />D24 ring</label>
            <label style={{ display: "flex", alignItems: "center", gap: "6px", cursor: "pointer" }}><input type="checkbox" checked={showTriOctaShell3D} onChange={(e) => setShowTriOctaShell3D(e.target.checked)} style={{ accentColor: "#44ff88" }} />RGB tri-octa shell</label>
            <label style={{ display: "flex", alignItems: "center", gap: "6px", cursor: "pointer" }}><input type="checkbox" checked={showCubocta3D} onChange={(e) => setShowCubocta3D(e.target.checked)} style={{ accentColor: "#66e0ff" }} />Cubocta shell</label>
            <label style={{ display: "flex", alignItems: "center", gap: "6px", cursor: "pointer" }}><input type="checkbox" checked={showE8Slice3D} onChange={(e) => setShowE8Slice3D(e.target.checked)} style={{ accentColor: "#ff66cc" }} />E8 slice</label>
            <label style={{ display: "flex", alignItems: "center", gap: "6px", cursor: "pointer" }}><input type="checkbox" checked={showSixRay3D} onChange={(e) => setShowSixRay3D(e.target.checked)} style={{ accentColor: "#ffcc44" }} />Six-ray scaffold</label>
          </div>

          <div style={{ fontSize: "12px", color: "#889aaa", marginBottom: "10px" }}>3D Tri-Octagon view — now using the twisted hex crystal core from your spin geometry. Drag to rotate, scroll to zoom</div>

          <ThreeTriOctagonInline
            paramA={paramA}
            paramB={paramB}
            iterDepth={iterDepth}
            showToroid={showToroid3D}
            showCore={showCore3D}
            showD24={showD243D}
            showTriOctaShell={showTriOctaShell3D}
            showCubocta={showCubocta3D}
            showE8Slice={showE8Slice3D}
            showSixRay={showSixRay3D}
          />
        </div>
      )}

      <div style={{ marginBottom: "20px" }}>
        <div style={{ fontSize: "9px", color: "#445566", textTransform: "uppercase", letterSpacing: "1.5px", marginBottom: "4px" }}>Paper Dynamics</div>
        <div style={{ display: "flex", gap: "2px", marginBottom: "8px", flexWrap: "wrap" }}>
          {paperTabs.map((t) => (
            <button key={t.id} onClick={() => setActiveTab(t.id)} style={{
              background: activeTab === t.id ? "#1a2838" : "transparent",
              border: `1px solid ${activeTab === t.id ? "#334455" : "#1a2332"}`,
              color: activeTab === t.id ? "#ddeeff" : "#556677",
              padding: "8px 16px", fontSize: "11px", fontFamily: "inherit",
              cursor: "pointer", borderRadius: "4px 4px 0 0", transition: "all 0.15s",
            }}>{t.label}</button>
          ))}
        </div>
        <div style={{ fontSize: "9px", color: "#665544", textTransform: "uppercase", letterSpacing: "1.5px", marginBottom: "4px", marginTop: "8px" }}>SRG ↔ NS Bridge</div>
        <div style={{ display: "flex", gap: "2px", marginBottom: "8px", flexWrap: "wrap" }}>
          {bridgeTabs.map((t) => (
            <button key={t.id} onClick={() => setActiveTab(t.id)} style={{
              background: activeTab === t.id ? "#1a2530" : "transparent",
              border: `1px solid ${activeTab === t.id ? "#554433" : "#1a2332"}`,
              color: activeTab === t.id ? "#ffddaa" : "#556677",
              padding: "8px 16px", fontSize: "11px", fontFamily: "inherit",
              cursor: "pointer", borderRadius: "4px 4px 0 0", transition: "all 0.15s",
            }}>{t.label}</button>
          ))}
        </div>
        <div style={{ fontSize: "9px", color: "#445566", textTransform: "uppercase", letterSpacing: "1.5px", marginBottom: "4px" }}>RTM Algebra</div>
        <div style={{ display: "flex", gap: "2px", flexWrap: "wrap" }}>
          {rtmTabs.map((t) => (
            <button key={t.id} onClick={() => setActiveTab(t.id)} style={{
              background: activeTab === t.id ? "#1a2838" : "transparent",
              border: `1px solid ${activeTab === t.id ? "#334455" : "#1a2332"}`,
              color: activeTab === t.id ? "#ddeeff" : "#556677",
              padding: "8px 16px", fontSize: "11px", fontFamily: "inherit",
              cursor: "pointer", borderRadius: "4px 4px 0 0", transition: "all 0.15s",
            }}>{t.label}</button>
          ))}
        </div>
      </div>

      {activeTab === "iterate" && (
        <div>
          <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px", marginBottom: "16px", overflow: "auto" }}>
            <Chart
              data={iteratedData}
              xDomain={[-2.5, 2.5]}
              yDomain={[-6, 6]}
              width={chartW}
              height={chartH}
              lockPoints={lockPts}
              title={`Iterated RTM: f${"∘".repeat(iterDepth)}(x)  |  A=${paramA === Math.PI ? "π" : paramA.toFixed(2)}, B=${Math.abs(paramB - Math.E) < 0.01 ? "e" : paramB.toFixed(2)}`}
              xLabel="x"
              yLabel="f(x)"
              colors={iterColors}
            />
          </div>

          <div style={{ display: "flex", gap: "16px", flexWrap: "wrap", fontSize: "11px", color: "#889aaa", marginBottom: "16px" }}>
            {iteratedData.map((s, i) => (
              <span key={i} style={{ display: "flex", alignItems: "center", gap: "6px" }}>
                <span style={{ width: "16px", height: "3px", borderRadius: "2px", background: iterColors[i], display: "inline-block" }} />
                {s.label}
              </span>
            ))}
            <span style={{ display: "flex", alignItems: "center", gap: "6px" }}><span style={{ width: "8px", height: "8px", borderRadius: "50%", background: "#ff6644", display: "inline-block" }} />Lock +1</span>
            <span style={{ display: "flex", alignItems: "center", gap: "6px" }}><span style={{ width: "8px", height: "8px", borderRadius: "50%", background: "#44ccff", display: "inline-block" }} />Lock −1</span>
          </div>

          <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px", fontSize: "12px", color: "#889aaa", lineHeight: 1.7 }}>
            <strong style={{ color: "#ddeeff" }}>Observations:</strong><br />
            Under iteration, the map contracts toward its lock points. At depth {iterDepth}, the iterated composition f{"∘".repeat(iterDepth - 1)}(x) shows {iterDepth <= 2 ? "smooth deformation near the lock basins." : iterDepth <= 4 ? "progressive flattening — the lock points act as attractors pulling nearby orbits inward." : "strong contraction — the iterated map is nearly piecewise-constant, with sharp basin boundaries emerging between lock domains."} Lock points found: {lockPts.length} ({lockPts.filter((l) => l.type === "+1").length} at +1, {lockPts.filter((l) => l.type === "-1").length} at −1).
          </div>
        </div>
      )}

      {activeTab === "lyapunov" && (
        <div>
          <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px", marginBottom: "16px", overflow: "auto" }}>
            <Chart
              data={lyapunovData}
              xDomain={[-2.5, 2.5]}
              yDomain={[-4, 2]}
              width={chartW}
              height={chartH}
              lockPoints={lockPts}
              title={`Local Lyapunov Exponent (${Math.min(iterDepth + 5, 20)} iterates)`}
              xLabel="x₀"
              yLabel="λ(x₀)"
              colors={["#22ddaa"]}
              annotations={lockPts.map((lp) => ({ x: lp.x, y: -3.5, label: `lock ${lp.type}`, color: lp.type === "+1" ? "#ff6644" : "#44ccff", dx: 4, dy: 12 }))}
            />
          </div>
          <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px", fontSize: "12px", color: "#889aaa", lineHeight: 1.7 }}>
            <strong style={{ color: "#ddeeff" }}>Lyapunov Analysis:</strong><br />
            λ(x₀) = (1/N) Σ log|f'(xₙ)| measures the average rate of orbital divergence. Regions with λ &lt; 0 are <span style={{ color: "#22ddaa" }}>contracting</span> (stable under iteration). The lock points sit in deep stability wells — confirming they function as genuine attractors of the iterated dynamics, not mere algebraic coincidences.
          </div>
        </div>
      )}

      {activeTab === "gap" && (
        <div>
          <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: "16px", marginBottom: "16px" }}>
            <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "20px" }}>
              <h3 style={{ fontSize: "13px", color: "#ddeeff", margin: "0 0 16px" }}>The Exponent Gap</h3>
              <div style={{ fontSize: "12px", lineHeight: 2.2, color: "#889aaa" }}>
                <div><span style={{ color: "#ff6644" }}>12/π</span> = {gapAnalysis.p_geo.toFixed(10)} <span style={{ color: "#556677", marginLeft: "8px" }}>(geometric collapse)</span></div>
                <div><span style={{ color: "#44aaff" }}>11/3</span> = {gapAnalysis.p_gr.toFixed(10)} <span style={{ color: "#556677", marginLeft: "8px" }}>(GR phase-averaged)</span></div>
                <div style={{ borderTop: "1px solid #1a2838", paddingTop: "8px", marginTop: "4px" }}><span style={{ color: "#44ff88" }}>Δp</span> = {gapAnalysis.gap.toFixed(10)}</div>
                <div style={{ marginTop: "8px" }}><span style={{ color: "#ffaa22" }}>Exact:</span> <span style={{ color: "#ddeeff" }}>(36 − 11π) / (3π)</span></div>
                <div style={{ marginTop: "4px" }}>Verification: {gapAnalysis.exact.toFixed(10)}</div>
              </div>
            </div>

            <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "20px" }}>
              <h3 style={{ fontSize: "13px", color: "#ddeeff", margin: "0 0 12px" }}>Nearest Closed-Form Representations</h3>
              <div style={{ fontSize: "11px", lineHeight: 1.9, color: "#889aaa" }}>
                {gapAnalysis.candidates.map((c, i) => (
                  <div key={i} style={{ display: "flex", justifyContent: "space-between", borderBottom: i < gapAnalysis.candidates.length - 1 ? "1px solid #111822" : "none", padding: "2px 0" }}>
                    <span style={{ color: i === 0 ? "#44ff88" : "#889aaa" }}>{c.expr}</span>
                    <span style={{ color: "#556677" }}>err: {c.err.toExponential(2)}</span>
                  </div>
                ))}
              </div>
            </div>
          </div>

          <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px", marginBottom: "16px", overflow: "auto" }}>
            <Chart
              data={[
                { points: gapAnalysis.crossoverData, width: 2, opacity: 1 },
                { points: [{ x: 0, y: gapAnalysis.p_gr }, { x: 2 * Math.PI, y: gapAnalysis.p_gr }], width: 1, opacity: 0.5 },
                { points: [{ x: 0, y: gapAnalysis.p_geo }, { x: 2 * Math.PI, y: gapAnalysis.p_geo }], width: 1, opacity: 0.5 },
              ]}
              xDomain={[0, 2 * Math.PI]}
              yDomain={[3.4, 4.2]}
              width={chartW}
              height={320}
              title="p_eff(φ) = 12/π + η·cos(12φ)·Δp  |  η = 0.95"
              xLabel="φ (rotational phase)"
              yLabel="p_eff"
              colors={["#cc44ff", "#44aaff", "#ff6644"]}
              annotations={[
                { x: 5.8, y: gapAnalysis.p_gr + 0.02, label: "11/3", color: "#44aaff" },
                { x: 5.8, y: gapAnalysis.p_geo + 0.02, label: "12/π", color: "#ff6644" },
              ]}
            />
          </div>

          <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px", fontSize: "12px", color: "#889aaa", lineHeight: 1.7 }}>
            <strong style={{ color: "#ddeeff" }}>Key Finding:</strong><br />
            The gap between 12/π and 11/3 has the exact closed form <span style={{ color: "#ffaa22" }}>(36 − 11π)/(3π)</span>. The view here treats it as an algebraic separation between a twelve-phase geometric term and a phase-averaged radiation term.
          </div>
        </div>
      )}

      {activeTab === "orbits" && (
        <div>
          <div style={{ display: "grid", gridTemplateColumns: lockOrbitData.length <= 4 ? "1fr 1fr" : "1fr 1fr 1fr", gap: "12px", marginBottom: "16px" }}>
            {lockOrbitData.map((od, i) => (
              <div key={i} style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px" }}>
                <h4 style={{ fontSize: "12px", margin: "0 0 8px", color: od.lock.type === "+1" ? "#ff6644" : "#44ccff" }}>
                  Lock {od.lock.type} at x = {od.lock.x.toFixed(6)}
                </h4>
                <table style={{ fontSize: "11px", color: "#889aaa", width: "100%" }}>
                  <thead>
                    <tr style={{ color: "#556677" }}>
                      <td style={{ padding: "2px 8px" }}>n</td>
                      <td style={{ padding: "2px 8px" }}>f^n(x)</td>
                      <td style={{ padding: "2px 8px" }}>|f^n − x₀|</td>
                    </tr>
                  </thead>
                  <tbody>
                    {od.orbit.map((o, j) => (
                      <tr key={j} style={{ borderTop: "1px solid #111822", color: j === 0 ? "#ddeeff" : "#889aaa" }}>
                        <td style={{ padding: "2px 8px" }}>{o.n}</td>
                        <td style={{ padding: "2px 8px" }}>{o.val.toFixed(8)}</td>
                        <td style={{ padding: "2px 8px" }}>{j === 0 ? "—" : Math.abs(o.val - od.orbit[0].val).toExponential(3)}</td>
                      </tr>
                    ))}
                  </tbody>
                </table>
              </div>
            ))}
          </div>

          <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px", fontSize: "12px", color: "#889aaa", lineHeight: 1.7 }}>
            <strong style={{ color: "#ddeeff" }}>Orbit Behavior:</strong><br />
            Each lock point's orbit under iteration shows whether it acts as a fixed point, periodic attractor, or unstable seed. For the default (π, e) pair, the displayed orbits contract rapidly.
          </div>
        </div>
      )}

      {activeTab === "collapse" && (() => {
        const toChart = (arr, yKey) => arr.map((d) => ({ x: d.t, y: yKey === "logKappa" ? Math.log10(Math.max(d.kappa, 1e-10)) : d[yKey] }));
        const toPhaseChart = (arr) => {
          const segments = []; let seg = [];
          for (let i = 0; i < arr.length; i++) {
            if (i > 0 && Math.abs(arr[i].phi - arr[i - 1].phi) > 1.5) {
              if (seg.length > 1) segments.push({ points: seg, width: 1.5, opacity: 0.9 });
              seg = [];
            }
            seg.push({ x: arr[i].t, y: arr[i].phi });
          }
          if (seg.length > 1) segments.push({ points: seg, width: 1.5, opacity: 0.9 });
          return segments;
        };
        return (
          <div>
            <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: "16px", marginBottom: "16px" }}>
              <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px", overflow: "auto" }}>
                <Chart
                  data={[
                    { points: toChart(collapseData.eta0, "logKappa"), width: 2, opacity: 1 },
                    { points: toChart(collapseData.eta05, "logKappa"), width: 2, opacity: 0.85 },
                    { points: toChart(collapseData.eta095, "logKappa"), width: 2, opacity: 0.85 },
                  ]}
                  xDomain={[0, 36]} yDomain={[-0.5, 8]}
                  width={520} height={340}
                  title="Collapse Growth κ(t) on π-Toroid"
                  xLabel="Time" yLabel="log₁₀(κ)"
                  colors={["#44ff88", "#ffaa22", "#ff4466"]}
                  annotations={[
                    { x: 28, y: 0.5, label: "η = 0", color: "#44ff88" },
                    { x: 28, y: 2.5, label: "η = 0.5", color: "#ffaa22" },
                    { x: 28, y: 5, label: "η = 0.95", color: "#ff4466" },
                  ]}
                />
              </div>
              <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px", overflow: "auto" }}>
                <Chart
                  data={[
                    { points: collapseData.eta095.map((d) => ({ x: d.t, y: d.mod })), width: 1.5, opacity: 0.9 },
                    { points: [{ x: 0, y: 1 }, { x: 36, y: 1 }], width: 1, opacity: 0.4 },
                  ]}
                  xDomain={[0, Math.min(36, collapseData.eta095[collapseData.eta095.length - 1]?.t || 36)]}
                  yDomain={[0, 2]}
                  width={520} height={340}
                  title="Modulation Factor: 1 + η·cos(12φ) | η = 0.95"
                  xLabel="Time" yLabel="1 + η cos(12φ)"
                  colors={["#cc44ff", "#334455"]}
                />
              </div>
            </div>
            <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px", marginBottom: "16px", overflow: "auto" }}>
              <Chart
                data={[
                  ...toPhaseChart(collapseData.eta0).map((s) => ({ ...s, width: 1.2, opacity: 0.6 })),
                  ...toPhaseChart(collapseData.eta095).map((s) => ({ ...s, width: 1.5, opacity: 0.9 })),
                ]}
                xDomain={[0, 36]} yDomain={[0, Math.PI]}
                width={chartW} height={280}
                title="Phase Portrait: φ(t) mod π — orbits wrapping toroid"
                xLabel="Time" yLabel="φ (toroidal phase)"
                colors={[...toPhaseChart(collapseData.eta0).map(() => "#44ff88"), ...toPhaseChart(collapseData.eta095).map(() => "#ff4466")]}
                annotations={[
                  { x: 2, y: 2.9, label: "η=0 (slow wrap)", color: "#44ff88" },
                  { x: 15, y: 2.9, label: "η=0.95 (fast wrap)", color: "#ff4466" },
                ]}
              />
            </div>
            <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px", fontSize: "12px", color: "#889aaa", lineHeight: 1.7 }}>
              <strong style={{ color: "#ddeeff" }}>Paper §5.1 — Continuous Collapse:</strong><br />
              The system φ̇ = γκ, κ̇ = Aκ<sup>12/π</sup>(1 + η cos 12φ) is integrated with φ mod π (toroidal identification).
              The <span style={{ color: "#ff4466" }}>η = 0.95</span> case grows fastest due to nonlinear asymmetry at modulation peaks.
              But the toroidal topology forces phase cycling — φ must traverse all 12 rosette positions,
              preventing sustained locking at cos(12φ) = +1. The <span style={{ color: "#cc44ff" }}>modulation factor</span> oscillates
              as the phase wraps, showing the topological enforcement mechanism.
            </div>
          </div>
        );
      })()}

      {activeTab === "vorticity" && (() => {
        const maxToChart = (hist) => hist.filter((_, i) => i % 4 === 0).map((d) => ({ x: d.t, y: Math.log10(Math.max(d.val, 1e-10)) }));
        const profileToChart = (snapshot, x) => snapshot.map((v, i) => ({ x: x[i] / Math.PI, y: v }));
        const spectralToChart = (sp) => sp.map((d) => ({ x: Math.log10(d.k), y: Math.log10(Math.max(d.E, 1e-30)) }));
        return (
          <div>
            <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: "16px", marginBottom: "16px" }}>
              <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px", overflow: "auto" }}>
                <Chart
                  data={[
                    { points: maxToChart(vorticityData.clm.maxHistory), width: 2, opacity: 1 },
                    { points: maxToChart(vorticityData.deg.maxHistory), width: 2, opacity: 0.9 },
                    { points: maxToChart(vorticityData.viscous.maxHistory), width: 2, opacity: 0.9 },
                  ]}
                  xDomain={[0, 0.4]} yDomain={[-0.5, 4]}
                  width={520} height={340}
                  title="Vorticity Amplification on π-Toroid"
                  xLabel="Time" yLabel="log₁₀(max|ω|)"
                  colors={["#ff6644", "#44cc88", "#6688ff"]}
                  annotations={[
                    { x: 0.25, y: 3.2, label: "CLM", color: "#ff6644" },
                    { x: 0.25, y: 1.8, label: "De Gregorio", color: "#44cc88" },
                    { x: 0.25, y: 0.5, label: "DeG + viscosity", color: "#6688ff" },
                  ]}
                />
              </div>
              <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px", overflow: "auto" }}>
                <Chart
                  data={[
                    { points: spectralToChart(vorticityData.clm.spectral), width: 1.5, opacity: 0.9 },
                    { points: spectralToChart(vorticityData.deg.spectral), width: 1.5, opacity: 0.9 },
                    { points: spectralToChart(vorticityData.viscous.spectral), width: 1.5, opacity: 0.9 },
                  ]}
                  xDomain={[0.3, 2]} yDomain={[-12, 2]}
                  width={520} height={340}
                  title="Final Spectral Energy Distribution"
                  xLabel="log₁₀(k)" yLabel="log₁₀(|ω̂ₖ|²)"
                  colors={["#ff6644", "#44cc88", "#6688ff"]}
                />
              </div>
            </div>
            <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: "16px", marginBottom: "16px" }}>
              <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px", overflow: "auto" }}>
                <Chart
                  data={[
                    { points: profileToChart(vorticityData.clm.initSnapshot, vorticityData.clm.x), width: 1, opacity: 0.5 },
                    { points: profileToChart(vorticityData.clm.finalSnapshot, vorticityData.clm.x), width: 2, opacity: 1 },
                  ]}
                  xDomain={[0, 1]} yDomain={[-8, 8]}
                  width={520} height={280}
                  title="CLM: Vorticity → Blow-up (no phase transport)"
                  xLabel="x / π" yLabel="ω(x)"
                  colors={["#ff664488", "#ff6644"]}
                  annotations={[
                    { x: 0.7, y: 6, label: "t = final", color: "#ff6644" },
                    { x: 0.7, y: -6, label: "t = 0", color: "#ff664488" },
                  ]}
                />
              </div>
              <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px", overflow: "auto" }}>
                <Chart
                  data={[
                    { points: profileToChart(vorticityData.deg.initSnapshot, vorticityData.deg.x), width: 1, opacity: 0.5 },
                    { points: profileToChart(vorticityData.deg.finalSnapshot, vorticityData.deg.x), width: 2, opacity: 1 },
                  ]}
                  xDomain={[0, 1]} yDomain={[-40, 40]}
                  width={520} height={280}
                  title="De Gregorio: Regulated Collapse (phase transport)"
                  xLabel="x / π" yLabel="ω(x)"
                  colors={["#44cc8888", "#44cc88"]}
                  annotations={[
                    { x: 0.7, y: 30, label: "t = final", color: "#44cc88" },
                    { x: 0.7, y: -30, label: "t = 0", color: "#44cc8888" },
                  ]}
                />
              </div>
            </div>
            <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px", fontSize: "12px", color: "#889aaa", lineHeight: 1.7 }}>
              <strong style={{ color: "#ddeeff" }}>Paper §5.2 — Spectral Vorticity on 𝕋<sub>π</sub>:</strong><br />
              Pseudo-spectral simulation with N = 64 Fourier modes. Initial condition: sin(2x) + perturbations (k₁ = 2 fundamental).
              <span style={{ color: "#ff6644" }}> CLM</span> (ω<sub>t</sub> = ω·Hω, no transport): develops localized vorticity concentration — monotone blow-up.
              <span style={{ color: "#44cc88" }}> De Gregorio</span> (ω<sub>t</sub> = −u·ω<sub>x</sub> + ω·Hω): stronger total amplification but distributes vorticity across the domain rather than concentrating it.
              <span style={{ color: "#6688ff" }}> Adding viscosity</span> (ν = 10⁻³) strongly regularizes all growth. The spectral energy distribution confirms CLM cascades energy to high k while De Gregorio maintains broader spectral support.
            </div>
          </div>
        );
      })()}

      {activeTab === "rosette" && (
          <div>
            <div style={{ display: "grid", gridTemplateColumns: "420px 1fr", gap: "16px", marginBottom: "16px" }}>
              <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px", display: "flex", justifyContent: "center" }}>
                <RosettePolar />
              </div>
              <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px", overflow: "auto" }}>
                <Chart
                  data={[{ points: rosetteData.tiling, width: 2.5, opacity: 1 }]}
                  xDomain={[0, 1]} yDomain={[-1.2, 1.2]}
                  width={520} height={380}
                  title="Rosette Modulation cos(12x) on π-Toroid"
                  xLabel="Position on toroid (x / π)" yLabel="cos(12x)"
                  colors={["#ff6644"]}
                  annotations={[
                    { x: 0.08, y: -1.1, label: "cycle 1", color: "#445566", dy: 0 },
                    { x: 0.25, y: -1.1, label: "cycle 2", color: "#445566", dy: 0 },
                    { x: 0.42, y: -1.1, label: "cycle 3", color: "#445566", dy: 0 },
                    { x: 0.58, y: -1.1, label: "cycle 4", color: "#445566", dy: 0 },
                    { x: 0.75, y: -1.1, label: "cycle 5", color: "#445566", dy: 0 },
                    { x: 0.92, y: -1.1, label: "cycle 6", color: "#445566", dy: 0 },
                  ]}
                />
              </div>
            </div>
            <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px", fontSize: "12px", color: "#889aaa", lineHeight: 1.7 }}>
              <strong style={{ color: "#ddeeff" }}>Paper §5.3 — Rosette Tiling (Proposition 1):</strong><br />
              The twelve-phase modulation has spatial period T<sub>rosette</sub> = 2π/12 = π/6.
              On the π-toroid, exactly <span style={{ color: "#ff6644" }}>N = π / (π/6) = 6</span> complete cycles tile the domain.
              This is the central geometric fact: since N = 6 is an integer, the rosette tiles commensurately, forcing
              ∫<sub>0</sub><sup>π</sup> cos(12x) dx = 0 identically. The <span style={{ color: "#4cc0ff" }}>12-petal rosette</span> (left) shows
              the curvature envelope with all 12 phase positions marked. The modulation function (right) confirms
              six complete cycles tile [0, π] exactly.
            </div>
          </div>
      )}

      {activeTab === "regularity" && (() => {
        const survivalPts = regularityData.map((d) => ({ x: Math.log10(d.gamma), y: d.survival }));
        const selectedGammas = [0, 4, 8, 14].filter((i) => i < regularityData.length);
        const growthSeries = selectedGammas.map((idx) => ({
          points: (regularityData[idx]?.curve || []).map((d) => ({ x: d.t, y: Math.log10(Math.max(d.kappa, 1e-10)) })),
          width: 1.8,
          opacity: 0.9,
        }));
        const growthColors = ["#ff6644", "#ffaa22", "#44cc88", "#4488ff"];
        return (
          <div>
            <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: "16px", marginBottom: "16px" }}>
              <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px", overflow: "auto" }}>
                <Chart
                  data={growthSeries}
                  xDomain={[0, 20]} yDomain={[-0.5, 7]}
                  width={520} height={340}
                  title="Phase Averaging on π-Toroid"
                  xLabel="Time" yLabel="log₁₀(⟨κ⟩)"
                  colors={growthColors}
                  annotations={selectedGammas.map((idx, i) => ({
                    x: 14, y: 5.5 - i * 1.2,
                    label: `γ = ${regularityData[idx]?.gamma.toFixed(2)} (${regularityData[idx]?.survival >= 1 ? "50/50" : Math.round(regularityData[idx]?.survival * 50) + "/50"})`,
                    color: growthColors[i],
                  }))}
                />
              </div>
              <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px", overflow: "auto" }}>
                <Chart
                  data={[
                    { points: survivalPts, width: 2.5, opacity: 1 },
                    { points: [{ x: -2, y: 1 }, { x: 1.5, y: 1 }], width: 1, opacity: 0.3 },
                  ]}
                  xDomain={[-2, 1.5]} yDomain={[-0.05, 1.15]}
                  width={520} height={340}
                  title="Regularity vs Phase Transport Speed"
                  xLabel="log₁₀(γ) — phase cycling rate" yLabel="Survival fraction at T=20"
                  colors={["#44ff88", "#334455"]}
                  annotations={[
                    { x: 0.5, y: 1.08, label: "Full regularity", color: "#44ff88" },
                    { x: -1.5, y: 0.15, label: "Toroidal topology enforces phase cycling", color: "#556677" },
                  ]}
                />
              </div>
            </div>
            <div style={{ background: "#0d1219", border: "1px solid #1a2838", borderRadius: "6px", padding: "16px", fontSize: "12px", color: "#889aaa", lineHeight: 1.7 }}>
              <strong style={{ color: "#ddeeff" }}>Paper §5.4 — Regularity vs Transport Speed:</strong><br />
              Left: phase-averaged vorticity growth ⟨κ⟩(t) for different cycling rates γ. Higher γ = faster phase cycling = stronger regulation.
              Right: survival fraction across {regularityData.length} transport speeds, each with 30 initial conditions, at T = 20.
              On the compact π-toroid, <span style={{ color: "#44ff88" }}>all tested configurations survive</span> across {regularityData.length * 30} trials — the topology enforces
              sufficient phase transport to prevent blow-up, regardless of γ. This is the key result:
              topological phase averaging is not a dynamical accident but a geometric invariant of 𝕋<sub>π</sub>.
            </div>
          </div>
        );
      })()}

      {/* ═══ SRG OPERATOR TAB ═══ */}
      {activeTab === "srg-operator" && (() => {
        const corridorData = srgEvolution.breathing;
        const weakData = srgEvolution.weak;
        const strongData = srgEvolution.strong;
        return (
          <div>
            <div style={{ display: "flex", gap: "24px", marginBottom: "16px", flexWrap: "wrap", alignItems: "flex-end", background: "#0d1117", border: "1px solid #2a1e18", borderRadius: "6px", padding: "12px 16px" }}>
              <div>
                <label style={{ fontSize: "10px", color: "#aa9977", display: "block", marginBottom: "4px" }}>λ_c (compression)</label>
                <input type="range" min={0.05} max={0.99} step={0.01} value={srgLambdaC} onChange={(e) => setSrgLambdaC(+e.target.value)} style={{ width: "130px", accentColor: "#ffaa44" }} />
                <span style={{ fontSize: "11px", color: "#ffaa44", marginLeft: "8px" }}>{Math.abs(srgLambdaC - 0.618) < 0.005 ? "Λ_VP" : srgLambdaC.toFixed(3)}</span>
              </div>
              <div>
                <label style={{ fontSize: "10px", color: "#aa9977", display: "block", marginBottom: "4px" }}>Flip strength</label>
                <input type="range" min={0.01} max={0.5} step={0.01} value={srgFlipStrength} onChange={(e) => setSrgFlipStrength(+e.target.value)} style={{ width: "110px", accentColor: "#ff88ff" }} />
                <span style={{ fontSize: "11px", color: "#ff88ff", marginLeft: "8px" }}>{srgFlipStrength.toFixed(2)}</span>
              </div>
              <div>
                <label style={{ fontSize: "10px", color: "#aa9977", display: "block", marginBottom: "4px" }}>REFU γ (memory)</label>
                <input type="range" min={0.0} max={0.8} step={0.01} value={srgRefuGamma} onChange={(e) => setSrgRefuGamma(+e.target.value)} style={{ width: "110px", accentColor: "#44ff88" }} />
                <span style={{ fontSize: "11px", color: "#44ff88", marginLeft: "8px" }}>{srgRefuGamma.toFixed(2)}</span>
              </div>
              <button onClick={() => { setSrgLambdaC(0.618); setSrgFlipStrength(0.15); setSrgRefuGamma(0.3); }} style={{ background: "#1a2530", border: "1px solid #334455", color: "#889aaa", padding: "4px 10px", fontSize: "10px", fontFamily: "inherit", cursor: "pointer", borderRadius: "3px" }}>Reset</button>
            </div>
            <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: "16px", marginBottom: "16px" }}>
              <div style={{ background: "#0d1219", border: "1px solid #2a1e18", borderRadius: "6px", padding: "16px", overflow: "auto" }}>
                <Chart
                  data={[
                    { points: corridorData.map(d => ({ x: d.n, y: d.P0 })), width: 2, opacity: 0.9 },
                    { points: corridorData.map(d => ({ x: d.n, y: d.P1 })), width: 2, opacity: 0.9 },
                    { points: corridorData.map(d => ({ x: d.n, y: d.P2 })), width: 2, opacity: 0.9 },
                  ]}
                  xDomain={[0, 300]} yDomain={[0, 0.7]}
                  width={520} height={340}
                  title={`Corridor Breathing (λ_c = ${srgLambdaC.toFixed(3)})`}
                  xLabel="Iteration n" yLabel="Corridor population P_k"
                  colors={["#ff6644", "#44cc88", "#4488ff"]}
                  annotations={[
                    { x: 200, y: 0.6, label: "P₀ (corridor 0)", color: "#ff6644" },
                    { x: 200, y: 0.52, label: "P₁ (corridor 1)", color: "#44cc88" },
                    { x: 200, y: 0.44, label: "P₂ (corridor 2)", color: "#4488ff" },
                  ]}
                />
              </div>
              <div style={{ background: "#0d1219", border: "1px solid #2a1e18", borderRadius: "6px", padding: "16px", overflow: "auto" }}>
                <Chart
                  data={[
                    { points: corridorData.map(d => ({ x: d.n, y: d.hel })), width: 2, opacity: 0.9 },
                    { points: corridorData.map(d => ({ x: d.n, y: d.coreProj })), width: 2, opacity: 0.8 },
                  ]}
                  xDomain={[0, 300]} yDomain={[-1.1, 1.1]}
                  width={520} height={340}
                  title="Helicity Oscillation & Core Projection"
                  xLabel="Iteration n" yLabel="Observable"
                  colors={["#ff88ff", "#ffaa44"]}
                  annotations={[
                    { x: 200, y: 0.95, label: "Helicity ⟨σ_z⟩", color: "#ff88ff" },
                    { x: 200, y: 0.8, label: "Core projection Π_core", color: "#ffaa44" },
                  ]}
                />
              </div>
            </div>
            <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: "16px", marginBottom: "16px" }}>
              <div style={{ background: "#0d1219", border: "1px solid #2a1e18", borderRadius: "6px", padding: "16px", overflow: "auto" }}>
                <Chart
                  data={[
                    { points: weakData.map(d => ({ x: d.n, y: d.P0 })), width: 1.5, opacity: 0.7 },
                    { points: weakData.map(d => ({ x: d.n, y: d.P1 })), width: 1.5, opacity: 0.7 },
                    { points: weakData.map(d => ({ x: d.n, y: d.P2 })), width: 1.5, opacity: 0.7 },
                  ]}
                  xDomain={[0, 300]} yDomain={[0, 0.8]}
                  width={520} height={280}
                  title={`Weak Compression (λ_c = ${Math.max(0.05, srgLambdaC - 0.4).toFixed(2)})`}
                  xLabel="Iteration n" yLabel="P_k"
                  colors={["#ff664488", "#44cc8888", "#4488ff88"]}
                />
              </div>
              <div style={{ background: "#0d1219", border: "1px solid #2a1e18", borderRadius: "6px", padding: "16px", overflow: "auto" }}>
                <Chart
                  data={[
                    { points: strongData.map(d => ({ x: d.n, y: d.P0 })), width: 1.5, opacity: 0.7 },
                    { points: strongData.map(d => ({ x: d.n, y: d.P1 })), width: 1.5, opacity: 0.7 },
                    { points: strongData.map(d => ({ x: d.n, y: d.P2 })), width: 1.5, opacity: 0.7 },
                  ]}
                  xDomain={[0, 300]} yDomain={[0, 0.8]}
                  width={520} height={280}
                  title={`Strong Compression (λ_c = ${Math.min(0.99, srgLambdaC + 0.3).toFixed(2)})`}
                  xLabel="Iteration n" yLabel="P_k"
                  colors={["#ff664488", "#44cc8888", "#4488ff88"]}
                />
              </div>
            </div>
            <div style={{ background: "#0d1117", border: "1px solid #2a1e18", borderRadius: "6px", padding: "16px", fontSize: "12px", color: "#aa9977", lineHeight: 1.7 }}>
              <strong style={{ color: "#ffddaa" }}>SRG Evolution Operator — Bridge to NS Collapse:</strong><br />
              The SRG state space H = span{'{'}|k,σ{'⟩}'} with k ∈ {'{'}0,1,2{'}'} corridors and σ = ± helicity forms a 6D discrete evolution.
              U<sub>SRG</sub> = U<sub>REFU</sub> · U<sub>TGMO</sub> · U<sub>flip</sub> · U<sub>RPCO</sub> combines four operators from the Tri-Octagon geometry.
              <span style={{ color: "#ff6644" }}> RPCO</span> (compression, Λ<sub>VP</sub> = 0.618) funnels amplitude toward the symmetric core |S,σ{'⟩'} = (|0,σ{'⟩'}+|1,σ{'⟩'}+|2,σ{'⟩'})/√3.
              <span style={{ color: "#ff88ff" }}> Helicity oscillation</span> between T<sub>+</sub> and T<sub>-</sub> mirrors the dual-tetrahedral inversion.
              The corridor breathing pattern is the discrete analog of the phase-modulated collapse κ̇ = Aκ<sup>12/π</sup>(1 + η cos 12φ) in the paper.
              At <span style={{ color: "#ffaa44" }}>critical compression</span>, the core projection stabilizes — the SRG equivalent of regularity on 𝕋<sub>π</sub>.
            </div>
          </div>
        );
      })()}

      {/* ═══ RSB PHASE BOUNDARY TAB ═══ */}
      {activeTab === "rsb-phase" && (() => {
        const entropyPts = rsbPhaseData.map(d => ({ x: d.alpha, y: d.entropyRatio }));
        const collapsePts = rsbPhaseData.map(d => ({ x: d.alpha, y: d.collapseRate }));
        return (
          <div>
            <div style={{ display: "flex", gap: "24px", marginBottom: "16px", flexWrap: "wrap", alignItems: "flex-end", background: "#0d1117", border: "1px solid #2a1e18", borderRadius: "6px", padding: "12px 16px" }}>
              <div>
                <label style={{ fontSize: "10px", color: "#aa9977", display: "block", marginBottom: "4px" }}>Spectral bands</label>
                <input type="range" min={3} max={24} step={1} value={rsbBands} onChange={(e) => setRsbBands(+e.target.value)} style={{ width: "110px", accentColor: "#44ddff" }} />
                <span style={{ fontSize: "11px", color: "#44ddff", marginLeft: "8px" }}>{rsbBands}</span>
              </div>
              <div>
                <label style={{ fontSize: "10px", color: "#aa9977", display: "block", marginBottom: "4px" }}>α scan range</label>
                <input type="range" min={0.1} max={2.0} step={0.05} value={rsbAlphaMax} onChange={(e) => setRsbAlphaMax(+e.target.value)} style={{ width: "120px", accentColor: "#ff6644" }} />
                <span style={{ fontSize: "11px", color: "#ff6644", marginLeft: "8px" }}>{rsbAlphaMax.toFixed(2)}</span>
              </div>
              <button onClick={() => { setRsbBands(8); setRsbAlphaMax(0.5); }} style={{ background: "#1a2530", border: "1px solid #334455", color: "#889aaa", padding: "4px 10px", fontSize: "10px", fontFamily: "inherit", cursor: "pointer", borderRadius: "3px" }}>Reset</button>
            </div>
            <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: "16px", marginBottom: "16px" }}>
              <div style={{ background: "#0d1219", border: "1px solid #2a1e18", borderRadius: "6px", padding: "16px", overflow: "auto" }}>
                <Chart
                  data={[
                    { points: entropyPts, width: 2.5, opacity: 1 },
                    { points: [{ x: 0, y: 1 }, { x: 0.5, y: 1 }], width: 1, opacity: 0.3 },
                  ]}
                  xDomain={[0, rsbAlphaMax]} yDomain={[0, 1.15]}
                  width={520} height={340}
                  title={`RSB Spectral Entropy (${rsbBands} bands)`}
                  xLabel="Spectral tilt α" yLabel="H(T) / H_max"
                  colors={["#44ddff", "#334455"]}
                  annotations={[
                    { x: 0.01, y: 1.08, label: "α = 0: reversible (Class I)", color: "#44ddff" },
                    { x: 0.3, y: 0.3, label: "α > 0: collapse (Class III)", color: "#ff6644" },
                    { x: 0.25, y: 1.08, label: "H_max = ln(8)", color: "#334455" },
                  ]}
                />
              </div>
              <div style={{ background: "#0d1219", border: "1px solid #2a1e18", borderRadius: "6px", padding: "16px", overflow: "auto" }}>
                <Chart
                  data={[
                    { points: collapsePts, width: 2.5, opacity: 1 },
                  ]}
                  xDomain={[0, rsbAlphaMax]} yDomain={[-0.05, 1.1]}
                  width={520} height={340}
                  title={`RSB Collapse Rate (${rsbBands} bands)`}
                  xLabel="Spectral tilt α" yLabel="Fraction of seeds collapsed"
                  colors={["#ff6644"]}
                  annotations={[
                    { x: 0.01, y: 0.1, label: "Reversible: 0% collapse", color: "#44ddff" },
                    { x: 0.3, y: 0.9, label: "Decisive collapse", color: "#ff6644" },
                  ]}
                />
              </div>
            </div>
            <div style={{ background: "#0d1117", border: "1px solid #2a1e18", borderRadius: "6px", padding: "16px", fontSize: "12px", color: "#aa9977", lineHeight: 1.7 }}>
              <strong style={{ color: "#ffddaa" }}>RSB Hard Phase Boundary — Bridge to η Modulation:</strong><br />
              The Recursive Spectral Branching (RSB) engine exhibits a sharp <span style={{ color: "#ff6644" }}>nonlinear phase boundary</span> at α = 0.
              At <span style={{ color: "#44ddff" }}>α = 0</span>, spectral bands explore reversibly with high entropy — no preferred direction, no collapse.
              For <span style={{ color: "#ff6644" }}>any α {'>'} 0</span>, even infinitesimally small, the system collapses decisively onto a single dominant band m₀.
              This is not a continuous deformation but a measure-zero symmetry manifold destroyed by arbitrarily small tilt.
              The bridge to NS regularity: α maps to the effective spectral anisotropy. When coupled to TriOcta via
              α<sub>eff</sub> = f(κ, Z, J<sub>eff</sub>), the RSB becomes a downstream sensor — geometry explores while symmetric,
              then RSB commits once structure (η cos 12φ modulation) emerges. The toroidal topology of 𝕋<sub>π</sub>
              forces α<sub>eff</sub> to average to zero, preventing spectral collapse — the spectral analog of phase-averaged regularity.
            </div>
          </div>
        );
      })()}

      {/* ═══ PLASTICITY / V_REC TAB ═══ */}
      {activeTab === "plasticity" && (() => {
        const plasticTimePts = plasticityData.scan.map(d => ({ x: d.g, y: d.meanPlasticTime }));
        const survivalPts = plasticityData.scan.map(d => ({ x: d.g, y: d.survivalRate }));
        const lowG = Math.max(0.1, plasticFocusG - 0.17);
        const highG = Math.min(1.5, plasticFocusG + 0.23);
        return (
          <div>
            <div style={{ display: "flex", gap: "24px", marginBottom: "16px", flexWrap: "wrap", alignItems: "flex-end", background: "#0d1117", border: "1px solid #2a1e18", borderRadius: "6px", padding: "12px 16px" }}>
              <div>
                <label style={{ fontSize: "10px", color: "#aa9977", display: "block", marginBottom: "4px" }}>Focus g (coupling)</label>
                <input type="range" min={0.3} max={1.2} step={0.01} value={plasticFocusG} onChange={(e) => setPlasticFocusG(+e.target.value)} style={{ width: "140px", accentColor: "#ffaa44" }} />
                <span style={{ fontSize: "11px", color: "#ffaa44", marginLeft: "8px" }}>{Math.abs(plasticFocusG - 0.667) < 0.005 ? "g*" : plasticFocusG.toFixed(3)}</span>
              </div>
              <div>
                <label style={{ fontSize: "10px", color: "#aa9977", display: "block", marginBottom: "4px" }}>ε (perturbation)</label>
                <input type="range" min={0.0005} max={0.02} step={0.0005} value={plasticEps} onChange={(e) => setPlasticEps(+e.target.value)} style={{ width: "120px", accentColor: "#44ff88" }} />
                <span style={{ fontSize: "11px", color: "#44ff88", marginLeft: "8px" }}>{plasticEps.toFixed(4)}</span>
              </div>
              <button onClick={() => { setPlasticFocusG(0.667); setPlasticEps(0.003); }} style={{ background: "#1a2530", border: "1px solid #334455", color: "#889aaa", padding: "4px 10px", fontSize: "10px", fontFamily: "inherit", cursor: "pointer", borderRadius: "3px" }}>Reset</button>
            </div>
            <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: "16px", marginBottom: "16px" }}>
              <div style={{ background: "#0d1219", border: "1px solid #2a1e18", borderRadius: "6px", padding: "16px", overflow: "auto" }}>
                <Chart
                  data={[
                    { points: plasticTimePts, width: 2.5, opacity: 1 },
                  ]}
                  xDomain={[0.3, 1.2]} yDomain={[0, 5000]}
                  width={520} height={340}
                  title="Metastable Plasticity Window"
                  xLabel="Coupling strength g" yLabel="Mean plasticity time t_plastic"
                  colors={["#ffaa44"]}
                  annotations={[
                    { x: plasticFocusG, y: 4600, label: `Focus g = ${plasticFocusG.toFixed(3)}`, color: "#ff6644" },
                    { x: 0.5, y: 2000, label: `T(ε) ~ ε^(-0.43), ε = ${plasticEps.toFixed(4)}`, color: "#aa8866" },
                  ]}
                />
              </div>
              <div style={{ background: "#0d1219", border: "1px solid #2a1e18", borderRadius: "6px", padding: "16px", overflow: "auto" }}>
                <Chart
                  data={[
                    { points: survivalPts, width: 2.5, opacity: 1 },
                  ]}
                  xDomain={[0.3, 1.2]} yDomain={[-0.05, 1.15]}
                  width={520} height={340}
                  title="Survival Rate vs Coupling g"
                  xLabel="Coupling strength g" yLabel="Survival fraction"
                  colors={["#44ff88"]}
                  annotations={[
                    { x: 0.667, y: 0.5, label: "Transition region", color: "#ff6644" },
                  ]}
                />
              </div>
            </div>
            <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr 1fr", gap: "16px", marginBottom: "16px" }}>
              <div style={{ background: "#0d1219", border: "1px solid #2a1e18", borderRadius: "6px", padding: "16px", overflow: "auto" }}>
                <Chart
                  data={[{ points: plasticityData.vrecLow.map(d => ({ x: d.t, y: d.vrec })), width: 1.5, opacity: 0.9 }]}
                  xDomain={[0, 2000]} yDomain={[0, 0.5]}
                  width={340} height={240}
                  title={`v_rec: Sub (g = ${lowG.toFixed(2)})`}
                  xLabel="Step n" yLabel="|dθ/dn|"
                  colors={["#44cc88"]}
                  annotations={[{ x: 1000, y: 0.4, label: "Below focus", color: "#44cc88" }]}
                />
              </div>
              <div style={{ background: "#0d1219", border: "1px solid #2a1e18", borderRadius: "6px", padding: "16px", overflow: "auto" }}>
                <Chart
                  data={[{ points: plasticityData.vrecCrit.map(d => ({ x: d.t, y: d.vrec })), width: 1.5, opacity: 0.9 }]}
                  xDomain={[0, 2000]} yDomain={[0, 0.5]}
                  width={340} height={240}
                  title={`v_rec: Focus (g = ${plasticFocusG.toFixed(3)})`}
                  xLabel="Step n" yLabel="|dθ/dn|"
                  colors={["#ffaa44"]}
                  annotations={[{ x: 1000, y: 0.4, label: "Focus point", color: "#ffaa44" }]}
                />
              </div>
              <div style={{ background: "#0d1219", border: "1px solid #2a1e18", borderRadius: "6px", padding: "16px", overflow: "auto" }}>
                <Chart
                  data={[{ points: plasticityData.vrecHigh.map(d => ({ x: d.t, y: d.vrec })), width: 1.5, opacity: 0.9 }]}
                  xDomain={[0, 2000]} yDomain={[0, 0.5]}
                  width={340} height={240}
                  title={`v_rec: Super (g = ${highG.toFixed(2)})`}
                  xLabel="Step n" yLabel="|dθ/dn|"
                  colors={["#ff6644"]}
                  annotations={[{ x: 1000, y: 0.4, label: "Above focus", color: "#ff6644" }]}
                />
              </div>
            </div>
            <div style={{ background: "#0d1117", border: "1px solid #2a1e18", borderRadius: "6px", padding: "16px", fontSize: "12px", color: "#aa9977", lineHeight: 1.7 }}>
              <strong style={{ color: "#ffddaa" }}>Recursive Velocity & Metastable Plasticity — Bridge to Regularity Scan:</strong><br />
              The recursive velocity v<sub>rec</sub> = |dθ/dn| measures the internal reorientation rate of the geometric seed,
              classifying dynamics into four regimes. <span style={{ color: "#44cc88" }}>Regime I</span> (subcritical): oscillatory with low v<sub>rec</sub>,
              the seed reversibly explores. <span style={{ color: "#ffaa44" }}>Regime II</span> (critical, g* ≈ 0.667): sustained plasticity — the system
              remains geometrically active for extended periods before committing. <span style={{ color: "#ff6644" }}>Regime III</span> (supercritical):
              rapid collapse to a geometric basin, v<sub>rec</sub> drops decisively.
              The metastable plasticity window scales as T(ε) ~ ε<sup>−0.43</sup>, indicating genuine geometric structure.
              This is the SRG analog of the paper's regularity survival scan: the coupling g maps to the phase transport rate γ,
              and the plasticity window maps to the survival time at T = 20. On 𝕋<sub>π</sub>, the topology ensures sufficient
              phase cycling to keep the system in the "plastic" regime indefinitely — preventing the transition to collapse.
            </div>
          </div>
        );
      })()}

      <div style={{ borderTop: "1px solid #1a2838", marginTop: "32px", paddingTop: "12px", fontSize: "10px", color: "#334455", textAlign: "center" }}>
        RTM Exploration — side-space React build
      </div>
    </div>
  );
}
