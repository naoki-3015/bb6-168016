Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 202). *)
Lemma NUM74X266 : 111044478 = 111044479 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
