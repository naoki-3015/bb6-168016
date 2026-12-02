Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 109). *)
Lemma NUM76X350 : 6400829685 = 2 * 3200414841 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
