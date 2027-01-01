{
  description = "Standalone sandboxed Lean 4 compile & LSP server (FHS + bubblewrap runtime for NixOS)";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  };

  outputs = { self, nixpkgs }:
    let
      system = "x86_64-linux";
      pkgs = import nixpkgs { inherit system; };
      fhs = pkgs.buildFHSEnv {
        name = "lean-server-fhs";
        targetPkgs = p: with p; [
          rustc
          cargo
          rustfmt
          clippy
          pkg-config
          python3
          bubblewrap
          git
          curl
          zstd
          gnutar
          gzip
          coreutils
          findutils
          gnugrep
          gnused
          bash
          which
          gmp
          stdenv.cc.cc.lib
          zlib
          cacert
        ];
        profile = ''
          export PATH="$PWD/target/release''${PATH:+:$PATH}"
          export PYTHONPATH="$PWD/python''${PYTHONPATH:+:$PYTHONPATH}"
        '';
        runScript = "bash";
      };
    in {
      packages.${system} = {
        default = fhs;
        fhs = fhs;
      };
      devShells.${system}.default = fhs.env;
    };
}
