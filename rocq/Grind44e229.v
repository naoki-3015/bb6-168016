Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 304). *)
Lemma NUM76X717 : 87464522 = 87464524 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
