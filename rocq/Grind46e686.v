Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 632). *)
Lemma NUM78X1414 : 366381346 = 2 * 183190670 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
