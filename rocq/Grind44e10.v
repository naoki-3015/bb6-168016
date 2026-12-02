Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 107). *)
Lemma NUM76X348 : 6400829687 = 6400829689 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
