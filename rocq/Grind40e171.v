Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 252). *)
Lemma NUM72X1275 : 47324641 = 47324643 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
