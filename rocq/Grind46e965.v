Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 884). *)
Lemma NUM78X1791 : 101361407 = 2 * 12323370 + 76714667.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
