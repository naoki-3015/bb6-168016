Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 48). *)
Lemma NUM71X144 : 226818867 = 226818869 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
