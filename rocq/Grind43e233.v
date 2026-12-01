Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 308). *)
Lemma NUM75X674 : 203080043 = 2 * 93886848 + 15306347.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
