Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 297). *)
Lemma NUM76X340 : 88507373 = S (S 88507371).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
