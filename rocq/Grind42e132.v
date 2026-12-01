Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 217). *)
Lemma NUM74X322 : 83033124 = 83033126 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
