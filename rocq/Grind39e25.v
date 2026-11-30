Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 31). *)
Lemma NUM71X166 : 690615539 = S (S 690615537).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
