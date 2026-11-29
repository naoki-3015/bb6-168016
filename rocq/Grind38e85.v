Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 86). *)
Lemma NUM70X14 : 50857620 = 2 * 25428807 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
