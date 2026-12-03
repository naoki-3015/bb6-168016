Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 789). *)
Lemma NUM78X4085 : 178158947 = 178158949 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
