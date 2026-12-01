Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 269). *)
Lemma NUM75X1400 : 329971546 = S 329971545.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
