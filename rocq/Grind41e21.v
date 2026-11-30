Require Import Arith Lia.

(* NUM73X factored numeral identities (chunk 9). *)
Lemma NUM73X16 : 366492895222 = 366492895224 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
