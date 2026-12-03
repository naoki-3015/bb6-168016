Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 586). *)
Lemma NUM78X1081 : 562367694 = 562367696 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
