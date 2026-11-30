Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 18). *)
Lemma NUM71X6 : 3052983440 = 3052983442 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
