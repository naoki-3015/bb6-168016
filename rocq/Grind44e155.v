Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 238). *)
Lemma NUM76X117 : 170379590 = 170379592 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
