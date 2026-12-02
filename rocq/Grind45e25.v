Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 31). *)
Lemma NUM77X17 : 116586680768 = S 116586680767.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
