Require Import Arith Lia.

(* NUM67X factored numeral identities (chunk 54). *)
Lemma NUM67X306 : 142091710 = 142091711 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67X145 : 15093541 = 2 * 925764 + 13242013.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
