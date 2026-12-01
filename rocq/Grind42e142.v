Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 226). *)
Lemma NUM74X330 : 78674490 = 78674492 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
