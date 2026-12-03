Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 816). *)
Lemma NUM78X536 : 158726500 = 158726502 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
