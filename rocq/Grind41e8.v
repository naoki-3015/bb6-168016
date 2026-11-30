Require Import Arith Lia.

(* NUM73X factored numeral identities (chunk 16). *)
Lemma NUM73X14 : 157288989893 = S 157288989892.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
