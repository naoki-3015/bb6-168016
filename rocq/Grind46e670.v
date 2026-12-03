Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 618). *)
Lemma NUM78X1623 : 445833793 = 2 * 222916895 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
