Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 59). *)
Lemma NUM70X141 : 270729286 = 270729288 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
