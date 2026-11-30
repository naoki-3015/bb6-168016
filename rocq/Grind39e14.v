Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 21). *)
Lemma NUM71X167 : 2589186773 = S 2589186772.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
