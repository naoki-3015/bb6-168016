Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 19). *)
Lemma NUM71X7 : 3052983438 = 3052983440 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
