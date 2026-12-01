Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 222). *)
Lemma NUM74X267 : 82500693 = 82500695 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
