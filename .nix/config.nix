{
  ## DO NOT CHANGE THIS
  format = "1.0.0";
  ## unless you made an automated or manual update
  ## to another supported format.

  attribute = "wasmcert";

  default-bundle = "9.2";

  # one bundle per GH actions file
  bundles."9.2" = {
    rocqPackages.rocq-core.override.version = "9.2";
    rocqPackages.coq.override.version = "9.2";
  };
  bundles."9.3" = {
    rocqPackages.rocq-core.override.version = "9.3";
    rocqPackages.coq.override.version = "9.3";
    # CompCert does not officially support 9.3 yet. Keep this workaround
    # scoped to this bundle, and check all proofs with the selected Rocq.
    rocqPackages.compcert.override.version = {
      version = "unstable-2026-11-24";
      location = {
        rev = "71262a2fb1b7e6c586cdb8cb084467d48ebced1d";
        sha256 = "19asp0gbrsly3wxw536a6yhds4zps6fsnrxar9pjvqnz60wjhlr7";
      };
    };
    rocqPackages.compcert.overrideAttrs = old: {
      # Master's bundled MenhirLib already supports Rocq 9.3.
      configurePhase =
        builtins.replaceStrings [ "-use-external-MenhirLib" ] [ "" ] old.configurePhase
        + " -ignore-coq-version";
      propagatedBuildInputs = builtins.filter
        (pkg: (pkg.pname or "") != "MenhirLib")
        old.propagatedBuildInputs;
    };
  };

  ## Cachix caches to use in CI
  ## Below we list some standard ones
  cachix.coq = { };
  cachix.math-comp = { };
  cachix.coq-community = { };

  ## If you have write access to one of these caches you can
  ## provide the auth token or signing key through a secret
  ## variable on GitHub. Then, you should give the variable
  ## name here. For instance, coq-community projects can use
  ## the following line instead of the one above:
  # cachix.coq-community.authToken = "CACHIX_AUTH_TOKEN";

  ## Note that here, CACHIX_AUTH_TOKEN and CACHIX_SIGNING_KEY
  ## are the names of secret variables. They are set in
  ## GitHub's web interface.
}
