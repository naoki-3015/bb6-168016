Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 263). *)
Lemma NUM72X268 : 45147278 = 45147279 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
