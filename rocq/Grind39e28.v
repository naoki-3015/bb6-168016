Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 34). *)
Lemma NUM71X165 : 690615538 = S 690615537.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
