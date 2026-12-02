Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 105). *)
Lemma NUM76X351 : 6400829690 = 2 * 3200414841 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
