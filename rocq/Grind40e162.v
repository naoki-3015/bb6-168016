Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 244). *)
Lemma NUM72X680 : 53354095 = S 53354094.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
