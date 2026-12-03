Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 504). *)
Lemma NUM78X2186 : 813955296 = S 813955295.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
