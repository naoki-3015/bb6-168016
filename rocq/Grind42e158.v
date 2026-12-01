Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 240). *)
Lemma NUM74X420 : 69440262 = 69440264 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
