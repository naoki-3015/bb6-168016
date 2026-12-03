Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 587). *)
Lemma NUM78X1082 : 562367692 = 562367694 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
