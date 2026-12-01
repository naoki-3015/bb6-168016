Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 142). *)
Lemma NUM74X669 : 564155996 = S 564155995.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
