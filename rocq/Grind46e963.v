Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 882). *)
Lemma NUM78X1789 : 101361409 = 101361411 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
