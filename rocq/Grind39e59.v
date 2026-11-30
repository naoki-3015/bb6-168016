Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 62). *)
Lemma NUM71X9 : 83962874 = S 83962873.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
