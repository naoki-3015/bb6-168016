Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 87). *)
Lemma NUM70X13 : 50857617 = 2 * 25428807 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
