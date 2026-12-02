Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 3). *)
Lemma NUM77X4 : 11684714049072 = 2 * 1959700014301 + 7765314020470.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
