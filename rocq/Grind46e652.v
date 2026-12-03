Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 601). *)
Lemma NUM78X3089 : 511824025 = S 511824024.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
