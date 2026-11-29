Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 58). *)
Lemma NUM70X136 : 270729288 = 270729290 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
