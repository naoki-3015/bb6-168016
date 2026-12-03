Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 592). *)
Lemma NUM78X427 : 558158988 = 2 * 119376738 + 319405512.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
