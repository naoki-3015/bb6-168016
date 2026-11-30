Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 266). *)
Lemma NUM72X446 : 41062592 = 41062594 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
