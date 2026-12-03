Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 654). *)
Lemma NUM78X1167 : 331964358 = 2 * 165982176 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
