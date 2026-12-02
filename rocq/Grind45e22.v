Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 29). *)
Lemma NUM77X13 : 116586680768 = 116586680769 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
