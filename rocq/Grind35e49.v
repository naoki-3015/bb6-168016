Require Import Arith Lia.

(* NUM67X factored numeral identities (chunk 53). *)
Lemma NUM67X498 : 194603524 = S 194603523.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67X144 : 15093541 = 15093543 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
