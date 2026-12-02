Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 168). *)
Lemma NUM76X848 : 648181830 = S 648181829.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
