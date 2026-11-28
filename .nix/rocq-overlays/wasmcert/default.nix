{
  lib,
  mkRocqDerivation,
  callPackage,
  rocq-core,
  stdlib,
  flocq,
  parseque,
  mathcomp-boot,
  compcert,
  ExtLib,
  version ? null,
}:

mkRocqDerivation {
  pname = "wasm";
  opam-name = "rocq-wasm";
  repo = "WasmCert-Coq";
  owner = "WasmCert";

  inherit version;
  defaultVersion =
    let
      case = rocq: mc: out: {
        cases = [
          rocq
          mc
        ];
        inherit out;
      };
    in
    lib.switch
      [ rocq-core.rocq-version mathcomp-boot.version ]
      [
        (case (lib.versions.range "8.20" "9.2") (lib.versions.range "2.4" "2.6") "2.2.0")
      ]
      null;

  release."2.1.0".hash = "sha256-k094mxDLLeelYP+ABm+dm6Y5YrachrbhNeZhfwLHNRo=";
  release."2.2.0".hash = "sha256-GsfNpXgCG6XGqDE+bekzwZsWIHyjDTzWRuNnjCtS/88=";

  mlPlugin = true;
  useDune = true;

  propagatedBuildInputs = [
    stdlib
    ExtLib
    mathcomp-boot
    parseque
    flocq
    compcert
  ];

  buildInputs = [
    rocq-core.ocamlPackages.mdx
    rocq-core.ocamlPackages.linenoise
    rocq-core.ocamlPackages.wasm
  ];

  releaseRev = v: "v${v}";

  passthru.tests.HelloWorld = callPackage ./test.nix { };

  meta = {
    description = "Wasm mechanisation in Rocq";
    maintainers = with lib.maintainers; [ womeier ];
    license = lib.licenses.mit;
  };
}
