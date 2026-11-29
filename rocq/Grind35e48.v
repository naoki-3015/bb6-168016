Require Import Arith Lia.

(* NUM67X factored numeral identities (chunk 52). *)
Lemma NUM67X496 : 194603524 = S 194603523.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67X143 : 15093543 = 15093545 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
