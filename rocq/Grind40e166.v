Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 248). *)
Lemma NUM72X1279 : 47324649 = 47324648 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
