Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 268). *)
Lemma NUM72X452 : 41062588 = 41062590 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
