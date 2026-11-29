Require Import Arith Lia.

(* NUM67X factored numeral identities (chunk 51). *)
Lemma NUM67X497 : 299764540 = S 299764539.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM67X138 : 15093545 = 15093547 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
