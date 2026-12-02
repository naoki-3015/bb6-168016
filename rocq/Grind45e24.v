Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 30). *)
Lemma NUM77X15 : 116586680768 = 2 * 58293340382 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
