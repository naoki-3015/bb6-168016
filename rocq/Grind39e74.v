Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 76). *)
Lemma NUM71X74 : 45751914 = S 45751913.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
