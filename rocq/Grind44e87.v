Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 177). *)
Lemma NUM76X815 : 513349518 = 513349519 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
